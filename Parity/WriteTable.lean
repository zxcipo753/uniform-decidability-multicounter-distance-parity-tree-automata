module
public import Parity.TransferLabels
@[expose] public section
namespace Parity
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 65536

variable {S Q O R B D X : Type} {k d : ℕ}

def Book.rank [DecidableEq B] (b : Book X B) (x : X) := b.keys.idxOf (b.key x)

theorem rank_bound [DecidableEq B] (b : Book X B) (x : X) : b.rank x < b.keys.length :=
  List.idxOf_lt_length_iff.mpr ((b.valid _).mpr ⟨_,rfl⟩)

theorem rank_inj [DecidableEq B] (b : Book X B) : Function.Injective b.rank := by
  intro x y e
  have h : b.keys[b.rank x]'(rank_bound b x) = b.key x := List.getElem_idxOf _
  have t : b.keys[b.rank y]'(rank_bound b y) = b.key y := List.getElem_idxOf _
  exact b.inj (h.symm.trans ((congrArg b.keys.get (Fin.ext e)).trans t))

def Book.number [DecidableEq B] (b : Book X B) {n : ℕ} (e : b.keys.length = n) : X ≃ Fin n :=
  Equiv.ofBijective (fun x => ⟨b.rank x,e ▸ rank_bound b x⟩)
    ⟨fun _ _ h => rank_inj b (congrArg Fin.val h),by
      intro j
      have l : j.val < b.keys.length := e.symm ▸ j.isLt
      obtain ⟨x,hx⟩ := (b.valid _).mp (List.getElem_mem l)
      refine ⟨x,Fin.ext ?_⟩
      change b.keys.idxOf (b.key x) = j.val
      rw [hx,b.unique.idxOf_getElem]⟩

def slots (s : Book S S) (b : Book Q B) (o : Book O D) (r : Book R R) :=
  s.prod (b.prod (o.prod r))

variable [DecidableEq S] [DecidableEq R] [DecidableEq B] [DecidableEq D]

def addr (s : Book S S) (b : Book Q B) (o : Book O D) (r : Book R R)
    (x : S × Q × O × R) : Address :=
  (s.rank x.1,b.rank x.2.1,o.rank x.2.2.1,r.rank x.2.2.2)

def recordEntry (b : Book Q B) (e : Bool × Q × Fin (d+1) × List (Command k)) : Entry k :=
  (e.1,b.rank e.2.1,e.2.2.1.val,e.2.2.2.map letterOf)

def writeTable (s : Book S S) (b : Book Q B) (o : Book O D) (r : Book R R)
    (A : Mixed S Q O R k d) : RawTable k :=
  ((s.keys.length,b.keys.length-1,o.keys.length,r.keys.length-1),d,b.rank A.start,A.upper,
    (slots s b o r).items.map fun x =>
      (addr s b o r x,recordEntry b (A.next x.1 x.2.1 x.2.2.1 x.2.2.2)))

theorem fetch_written (s : Book S S) (b : Book Q B) (o : Book O D) (r : Book R R)
    (A : Mixed S Q O R k d) (x : S × Q × O × R) :
    fetch (writeTable s b o r A) (addr s b o r x) =
      recordEntry b (A.next x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  have inj : Function.Injective (addr s b o r) := by
    rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ e
    simp only [addr,Prod.mk.injEq,(rank_inj s).eq_iff,(rank_inj b).eq_iff,(rank_inj o).eq_iff,
      (rank_inj r).eq_iff] at e
    obtain ⟨rfl,rfl,rfl,rfl⟩ := e
    rfl
  let f := fun x : S × Q × O × R => recordEntry b (A.next x.1 x.2.1 x.2.2.1 x.2.2.2)
  suffices ∀ l : List (S × Q × O × R), x ∈ l →
      (l.map fun y => (addr s b o r y,f y)).lookup (addr s b o r x) = some (f x) by
    exact congrArg (fun z : Option (Entry k) => z.getD (false,0,0,[])) (this _ (book_mem _ x))
  intro l h
  induction l with
  | nil => contradiction
  | cons y l ih =>
    by_cases e : x = y
    · subst y; simp
    have ne : addr s b o r x ≠ addr s b o r y := fun q => e (inj q)
    simp only [List.map_cons,List.lookup_cons,beq_eq_false_iff_ne.mpr ne]
    exact ih ((List.mem_cons.mp h).resolve_left e)

structure TableIso {S Q O R S' Q' O' R' : Type} {k d e : ℕ}
    (A : Mixed S Q O R k d) (N : Mixed S' Q' O' R' k e) where
  letter : S ≃ S'
  state : Q ≃ Q'
  offer : O ≃ O'
  reply : R ≃ R'
  init : N.start = state A.start
  signs : N.upper = A.upper
  step : ∀ s q o r,
    let x := A.next s q o r
    let y := N.next (letter s) (state q) (offer o) (reply r)
    y.1 = x.1 ∧ y.2.1 = state x.2.1 ∧ y.2.2.1.val = x.2.2.1.val ∧ y.2.2.2 = x.2.2.2

def tableIso [Nonempty R] (s : Book S S) (b : Book Q B) (o : Book O D) (r : Book R R)
    (A : Mixed S Q O R k d) :
    TableIso A (interpretTable (writeTable s b o r A)) := by
  have pos (n m : ℕ) (l : m < n) : n = n-1+1 := by omega
  let eq := pos _ _ (rank_bound b A.start)
  let er := pos _ _ (rank_bound r Classical.ofNonempty)
  refine ⟨s.number rfl,b.number eq,o.number rfl,r.number er,?_,rfl,?_⟩
  · apply Fin.ext
    change min (b.keys.length-1) (b.rank A.start) = b.rank A.start
    exact Nat.min_eq_right (by have := rank_bound b A.start; omega)
  intro a q u v
  let x := (a,q,u,v)
  let y := A.next a q u v
  let z := fetch (writeTable s b o r A) (addr s b o r x)
  have ez : z = recordEntry b y := fetch_written s b o r A x
  change z.1 = y.1 ∧ confine (b.keys.length-1) z.2.1 = b.number eq y.2.1 ∧
    min d z.2.2.1 = y.2.2.1.val ∧ z.2.2.2.map instructionOf = y.2.2.2
  rw [ez]
  refine ⟨rfl,Fin.ext ?_,Nat.min_eq_right (Nat.le_of_lt_succ y.2.2.1.isLt),instruction_roundtrip _⟩
  exact Nat.min_eq_right (show b.rank y.2.1 ≤ b.keys.length-1 by have := rank_bound b y.2.1; omega)

variable [Fintype S] [Fintype R] [Primcodable S] [Primcodable R] [Primcodable B] [Primcodable D]

theorem write_prim {Q O : ℕ → Type} {A : ∀ n, Mixed S (Q n) (O n) R k d}
    (h : MixedLabels A B D) :
    Primrec (fun i => writeTable (Book.const S) (h.states i) (h.offers i) (Book.const R) (A i)) := by
  let s := Book.const S
  let r := Book.const R
  let w := fun i => slots s (h.states i) (h.offers i) r
  have st := Primrec.list_length.comp h.stateKeys
  have ot := Primrec.list_length.comp h.offerKeys
  have head := (Primrec.const s.keys.length).pair ((Primrec.nat_sub.comp st (.const 1)).pair
    (ot.pair (.const (r.keys.length-1))))
  have pre := Primrec.list_idxOf.comp h.init h.stateKeys
  refine head.pair ((Primrec.const d).pair (pre.pair (h.signs.pair ?_)))
  apply via_id
  have keys : Primrec (fun i => (w i).keys) := prim_cart.comp (.const s.keys)
    (prim_cart.comp h.stateKeys (prim_cart.comp h.offerKeys (.const r.keys)))
  apply Via.rows w (Via.map (Via.base id) keys)
  let J := Σ i, S × Q i × O i × R
  let n := fun j : J => j.1
  let v := fun j : J => j.2
  let c := fun j : J => (j.1,(w j.1).key j.2)
  have z := Via.base c
  have q := z.left.map h.stateKeys
  have a := z.right.left.op (.fix s.keys) Primrec.list_idxOf
  have b := z.right.right.left.op q Primrec.list_idxOf
  have u := z.right.right.right.left.op (z.left.map h.offerKeys) Primrec.list_idxOf
  have t := z.right.right.right.right.op (.fix r.keys) Primrec.list_idxOf
  refine (a.both (b.both (u.both t))).both ?_
  let F := fun (j : J) x y => rowLabel (h.states j.1) ((A j.1).next x (v j).2.1 (v j).2.2.1 y)
  have row : Via c (fun j => F j (v j).1 (v j).2.2.2) := by
    apply Via.fixedCases (f := fun j => (v j).1) z.right.left (fun j x => F j x (v j).2.2.2)
    intro x
    apply Via.fixedCases (f := fun j => (v j).2.2.2) z.right.right.right.right (fun j => F j x)
    intro y
    exact h.step n z.left (fun j => (v j).2.1) (fun j => (v j).2.2.1)
      x y z.right.right.left z.right.right.right.left
  exact row.left.both ((row.right.left.op q Primrec.list_idxOf).both row.right.right)

end
end Parity
