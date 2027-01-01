module
public import Parity.SerialDefense

@[expose] public section
namespace Parity

abbrev SerialTable (Q O R I : Type) (k : ℕ) := Table (Site Q k) (O × Cmd) R I
abbrev SerialState (Q I : Type) (k : ℕ) := State (Site Q k) I

variable {S Q O R I : Type} {k d n : ℕ}
  {A : TreeAut S Q O R k d} {t : Tree S} {T : SerialTable Q O R I k}
  {V : SerialState Q I k → Prop}

def micro (T : SerialTable Q O R I k) (x : Site Q k) (i : I) (u : O) :=
  T x i (u,plain x.order (prescribe x)) false

def flush (T : SerialTable Q O R I k) (u : O) (q : Q) (h : Addr) (o : OrderMap k) (i : I) :
    (L : List (Action k)) → L.length ≤ k → OrderMap k × I
  | [], _ => (o,i)
  | a::L, bound =>
    let j := (micro T ⟨h,q,o,a::L,bound⟩ i u).2
    flush T u q (none :: h) (perm o a) j L (by simp only [List.length_cons] at bound; omega)

def fillAddr : ℕ → Addr → Addr
  | 0, h => h
  | m+1, h => fillAddr m (none::h)

def expandAddr (k : ℕ) : List Bool → Addr
  | [] => []
  | r::L => fillAddr k (some r::expandAddr k L)

theorem addr_inverse (k : ℕ) (l : List Bool) : readAddr (expandAddr k l) = l := by
  have fill : ∀ n h, readAddr (fillAddr n h) = readAddr h := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => exact fun h => ih (none :: h)
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [expandAddr,fill]
    exact congrArg (List.cons a) ih

def Checks (A : TreeAut S Q O R k d) (t : Tree S) (n : ℕ)
    (T : SerialTable Q O R I k) (V : SerialState Q I k → Prop)
    (r : SerialState Q I k → Fin (d+1) → Rank) :=
  ∀ x y p m, Edge (serialArena A t) n T V x y p m → Progress p (r x) (r y)

theorem table_checks (g : Defense (serialArena A t) n T V) : ∃ r, Checks A t n T V r := by
  let L : Policy (SerialState Q I k) := fun x p y => ∃ m, Edge (serialArena A t) n T V x y p m
  have w : ∀ (x : ℕ → SerialState Q I k) (p : ℕ → ℕ), (∀ i, True ∧ p i < d+1 ∧ L (x i) (p i) (x (i+1))) → (Wins p ↔ False) := by
    intro x p path
    choose m edge using fun i => (path i).2.2
    exact iff_false_intro (g.infinite x p m edge)
  obtain ⟨r,h⟩ := progress_ranks (U := fun _ => True) (T := L) w
  exact ⟨r,fun _ _ _ _ e => h _ _ _ trivial ⟨_,e⟩⟩

variable {r : SerialState Q I k → Fin (d+1) → Rank}

theorem quiet_step (hk : 0 < k) (g : Defense (serialArena A t) n T V)
    (check : Checks A t n T V r) (x : Site Q k) (i : I) (u : O)
    (v : Counts) (z : Values k) (valid : V ⟨x,i,v⟩) (low : Lower z x.order (consD v))
    (bound : ∀ j, act (prescribe x) z j ≤ n) :
    let a := micro T x i u
    let out := dispatch A t x u a.1
    let w := go v false (plain x.order (prescribe x))
    let y : SerialState Q I k := ⟨out.1,a.2,w⟩
    V y ∧ Lower (act (prescribe x) z) (perm x.order (prescribe x)) (consD w) ∧
      Progress out.2 (r ⟨x,i,v⟩) (r y) := by
  have allow : allowed n x.order (consD v) (prescribe x) := by
    cases e : prescribe x with
    | idle | reset => trivial
    | add j =>
      have b := bound j
      rw [e] at b
      simp only [act,↓reduceIte] at b
      exact (low j).trans_lt b
  have spec := plain_go x.order (prescribe x) v n
  let move := (u,plain x.order (prescribe x))
  let c := (⟨x,i,v⟩ : SerialState Q I k)
  have l : enabled (serialArena A t) n c move false := ⟨plain_spelling hk _ _,spec.1.mpr allow⟩
  let y := (dispatch A t x u (micro T x i u).1).1
  refine ⟨(g.reply c move false valid l).2 y rfl,?_,check _ _ _ _
    ⟨valid,move,false,y,l,rfl,rfl,rfl,rfl⟩⟩
  rw [spec.2]
  exact lower_action low _

theorem flush_valid (hk : 0 < k) (g : Defense (serialArena A t) n T V)
    (check : Checks A t n T V r) (q : Q) (u : O) (L : List (Action k))
    (b : L.length ≤ k) (h : Addr) (o : OrderMap k) (i : I) (v : Counts) (z : Values k)
    (valid : V ⟨⟨h,q,o,L,b⟩,i,v⟩) (low : Lower z o (consD v)) (safe : eachSafe n z L) :
    let a := flush T u q h o i L b
    ∃ w, let y : SerialState Q I k := ⟨idleSite (fillAddr L.length h) q a.1,a.2,w⟩
         V y ∧ Lower (executeAll z L) a.1 (consD w) ∧
           ∀ j : Fin (d+1), j.val%2 = 0 → r y j ≤ r ⟨⟨h,q,o,L,b⟩,i,v⟩ j := by
  induction L generalizing h o i v z with
  | nil => exact ⟨v,valid,low,fun _ _ => le_rfl⟩
  | cons a L ih =>
    have bd : ∀ j, act a z j ≤ n := by
      have t := safe.2
      cases L with
      | nil => exact t
      | cons => exact t.1
    obtain ⟨val,small,prog⟩ := quiet_step hk g check ⟨h,q,o,a::L,b⟩ i u v z valid low bd
    obtain ⟨w,p,lo,rk⟩ := ih (by simp only [List.length_cons] at b; omega) (none :: h)
      (perm o a) _ _ (act a z) val small safe.2
    exact ⟨w,p,lo,fun j e => (rk j e).trans (prog j e (Nat.zero_le _)).1⟩

end Parity
