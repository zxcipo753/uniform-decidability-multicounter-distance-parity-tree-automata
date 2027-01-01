module
public import Parity.BlockPaths

@[expose] public section
namespace Parity

abbrev Ledger (Q : Type) (k b d : ℕ) := Values k × AtNode Q k b × Fin (d+1)

variable {S Q O R : Type} {k b d N : ℕ}
  {A : TreeAut S Q O R k d} {t : Tree S}
  {U : AtNode Q k b → Prop} {T : Policy (AtNode Q k b)}

def reached (x : Site Q k) (z : Values k) (b : ℕ) : AtNode Q k b :=
  (readAddr x.node,x.state,pack b z)

def originAt (x : Site Q k) (l : Ledger Q k b d) : AtNode Q k b :=
  if x.todo.length = 0 then reached x l.1 b else l.2.1

def Due (T : Policy (AtNode Q k b)) (x : Site Q k) (l : Ledger Q k b d) :=
  let z := executeAll l.1 x.todo
  (∀ a, z a ≤ b) → T l.2.1 l.2.2.val (reached x z b)

def ReadyAt (U : AtNode Q k b → Prop) (T : Policy (AtNode Q k b)) (x : Site Q k)
    (l : Ledger Q k b d) :=
  U (originAt x l) ∧ (x.todo.length ≠ 0 → Due T x l)

def book (x : Site Q k) (l : Ledger Q k b d) (p : Fin (d+1)) : Ledger Q k b d :=
  (act (prescribe x) l.1,originAt x l,if x.todo.length = 0 then p else l.2.2)

theorem ledger_step (close : ∀ x p y, U x → p < d+1 → T x p y → U y)
    {x y : Site Q k} {l : Ledger Q k b d} {p : Fin (d+1)}
    (ok : ReadyAt U T x l) (due : Due T y (book x l p))
    (safe : ∀ a, (book x l p).1 a ≤ b)
    (sz : if x.todo.length = 0 then y.todo.length = k else
      y.todo.length+1 = x.todo.length ∧ p.val = 0) :
    ReadyAt U T y (book x l p) ∧
    BlockStep T k x.todo.length (originAt x l) l.2.2.val p.val
      y.todo.length (originAt y (book x l p)) (book x l p).2.2.val := by
  have sig : (book x l p).2.2.val =
      if x.todo.length = 0 then p.val else l.2.2.val := by simp [book,apply_ite Fin.val]
  by_cases z : y.todo.length = 0
  · have eq : originAt y (book x l p) = reached y (book x l p).1 b := ite_eq_left z
    have step : T (originAt x l) (book x l p).2.2.val (originAt y (book x l p)) := by
      rw [eq]
      simp only [Due,List.length_eq_zero_iff.mp z,executeAll] at due
      exact due safe
    refine ⟨⟨close _ _ _ ok.1 (book x l p).2.2.isLt step,fun h => (h z).elim⟩,sz,?_⟩
    simp only [↓reduceIte,z,← sig]
    exact step
  · have eq : originAt y (book x l p) = originAt x l := ite_eq_right z
    exact ⟨⟨eq.symm ▸ ok.1,fun _ => due⟩,sz,by simp only [ite_eq_right z,eq,sig,and_self]⟩

def SafeLedger (U : AtNode Q k (cap k N) → Prop) (T : Policy (AtNode Q k (cap k N)))
    (c : State (Site Q k) (Ledger Q k (cap k N) d)) :=
  ReadyAt U T c.point c.slot ∧ Credit N c.slot.1 c.point.order (consD c.counts)

theorem credit_bound {z : Values k} {o : OrderMap k} {v : Digits} (u : Credit N z o v) :
    ∀ i, z i ≤ cap k N := fun i => (Nat.le_add_right _ _).trans (u i)

def signalAt (A : TreeAut S Q O R k d) (t : Tree S) (x : Site Q k) (u : O) (r : R) : Fin (d+1) :=
  if x.todo.length = 0 then (A.next (t (readAddr x.node)) x.state u r).2.2.1 else 0

def ChooseAt (A : TreeAut S Q O R k d) (t : Tree S) (T : Policy (AtNode Q k b))
    (x : Site Q k) (l : Ledger Q k b d) (u : O) (r : R) :=
  let e := A.next (t (readAddr x.node)) x.state u r
  (∀ a, vector e.2.2.2 l.1 a ≤ b) →
    T (originAt x l) e.2.2.1.val (e.1 :: readAddr x.node,e.2.1,pack b (vector e.2.2.2 l.1))

theorem dispatch_step {x : Site Q k} {l : Ledger Q k b d} {u : O} {r : R}
    (ready : ReadyAt U T x l) (choice : x.todo.length = 0 → ChooseAt A t T x l u r) :
    let y := dispatch A t x u r
    let p := signalAt A t x u r
    y.2 = p.val ∧ y.1.order = perm x.order (prescribe x) ∧ Due T y.1 (book x l p) ∧
    (if x.todo.length = 0 then y.1.todo.length = k else
      y.1.todo.length+1 = x.todo.length ∧ p.val = 0) := by
  obtain ⟨v,q,o,L,h⟩ := x
  cases L with
  | nil =>
    refine ⟨rfl,rfl,?_,(actions_length _).trans rfl⟩
    have c := choice rfl
    simp only [ChooseAt] at c
    change (∀ i, executeAll l.1 (actions _) i ≤ b) → T _ _ (reached _ (executeAll l.1 (actions _)) b)
    rw [(actions_behavior (n := b)).1]
    exact c
  | cons a L =>
    have k := ready.2 (by simp)
    exact ⟨rfl,rfl,k,by simp [dispatch,signalAt]⟩

set_option maxHeartbeats 1400000 in
theorem serial_defender [Nonempty R] (fail : ¬ D A t (cap k N)) :
    Defender (serialArena A t) N (idleSite [] A.start (initialOrder k)) (fresh 0) := by
  classical
  obtain ⟨U,root,T,move,close,loss⟩ := fixed_defender fail
  let X := Site Q k
  let I := Ledger Q k (cap k N) d
  let V := SafeLedger (d := d) U T
  have answers : ∀ (x : X) (l : I) (u : O), ∃ r, ∀ q, V ⟨x,l,q⟩ →
      x.todo.length = 0 → ChooseAt A t T x l u r := by
    intro x l u
    by_cases active : (∃ q, V ⟨x,l,q⟩) ∧ x.todo.length = 0
    · obtain ⟨⟨q,v⟩,z⟩ := active
      obtain ⟨r,h⟩ := move _ v.1.1 u
      refine ⟨r,fun _ _ _ => ?_⟩
      have eq : originAt x l = reached x l.1 (cap k N) := ite_eq_left z
      change (∀ a, costAfter (originAt x l).2.2
        (A.next (t (originAt x l).1) (originAt x l).2.1 u r) a ≤ cap k N) →
          T (originAt x l) _ _ at h
      simp only [ChooseAt,eq,childState,costAfter,reached,unpack_pack (credit_bound v.2)] at h ⊢
      exact h
    · exact ⟨Classical.ofNonempty,fun q v z => (active ⟨⟨q,v⟩,z⟩).elim⟩
  choose reply chosen using answers
  let E := serialArena A t
  let F : Table X (O × Cmd) R I := fun x l u _ =>
    let r := reply x l u.1
    (r,book x l (signalAt A t x u.1 r))
  have step : ∀ c u τ y, V c → enabled E N c u τ →
      E.dest c.point u (ans F c u τ).1 = some y →
      let z := nextState E F c u τ y
      V z ∧ BlockStep T k c.point.todo.length (originAt c.point c.slot)
        c.slot.2.2.val (E.priority c.point u (ans F c u τ).1)
        z.point.todo.length (originAt z.point z.slot) z.slot.2.2.val := by
    rintro ⟨x,l,q⟩ u τ y v en dst
    let r := reply x l u.1
    let p := signalAt A t x u.1 r
    change some (dispatch A t x u.1 r).1 = some y at dst
    obtain rfl := Option.some.inj dst
    obtain ⟨pr,ord,due,sz⟩ := dispatch_step v.1 (chosen x l u.1 q v)
    have cr := spelled_credit (show spelled x.order (prescribe x) u.2 from en.1) en.2 v.2
    have g := ledger_step close v.1 due (credit_bound cr) sz
    refine ⟨⟨g.1,?_⟩,?_⟩
    · change Credit N _ (dispatch A t x u.1 r).1.order _
      rw [ord]
      exact cr
    · change BlockStep _ _ _ _ _ (dispatch A t x u.1 r).2 _ _ _
      rw [pr]
      exact g.2
  let init : I := (0,([],initial A _),0)
  refine ⟨I,F,V,init,⟨fun c u τ v l => ⟨trivial,fun y dst => (step c u τ y v l dst).1⟩,?_⟩,?_⟩
  · intro c p m path
    apply block_paths loss (fun j => (c j).point.todo.length)
      (fun j => originAt (c j).point (c j).slot) (fun j => (c j).slot.2.2.val) p
    intro j
    obtain ⟨v,u,τ,y,l,dst,eq,pr,_⟩ := path j
    rw [eq,pr]
    exact ⟨v.1.1,Nat.lt_succ_of_le ((serial_tree A t).2 _ _ _ _ l.1 dst),
      (step _ _ _ _ v l dst).2⟩
  · have zero : consD (fresh 0) = 0 := by funext i; cases i <;> rfl
    refine ⟨⟨root,fun h => (h rfl).elim⟩,?_⟩
    change Credit N 0 (initialOrder k) (consD (fresh 0))
    rw [zero]
    exact initial_credit _ _

end Parity
