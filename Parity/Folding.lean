module
public import Parity.Capped
public import Mathlib.Order.WellQuasiOrder
public import Mathlib.Logic.Encodable.Pi

@[expose] public section
namespace Parity

-- Select finitely many actual representatives below the original data.
theorem finite_floor {X : Type} {Y : Type*} [PartialOrder Y] [WellQuasiOrderedLE Y]
    (f : X → Y) : ∃ m, ∃ (rep : Fin m → X) (floorIdx : X → Fin m),
      ∀ x, f (rep (floorIdx x)) ≤ f x := by
  classical
  let M := {y | y ∈ Set.range f ∧ ∀ z ∈ Set.range f, ¬ z < y}
  have finite : M.Finite := by
    apply WellQuasiOrderedLE.finite_of_isAntichain
    intro a ha b hb ne le
    exact hb.2 a ha.1 (lt_of_le_of_ne le ne)
  let := finite.fintype
  let e := Fintype.equivFin M
  have rep : ∀ i : Fin (Fintype.card M), ∃ x, f x = (e.symm i).val := fun i =>
    (e.symm i).property.1
  choose g hg using rep
  have floorAt : ∀ x, ∃ i, f (g i) ≤ f x := by
    intro x
    obtain ⟨y,⟨mem,le⟩,lo⟩ := wellFounded_lt.has_min
      {z | z ∈ Set.range f ∧ z ≤ f x} ⟨f x,⟨x,rfl⟩,le_rfl⟩
    let a : M := ⟨y,mem,fun z hz lt => lo z ⟨hz,lt.le.trans le⟩ lt⟩
    refine ⟨e a,?_⟩
    rw [hg,Equiv.symm_apply_apply]
    exact le
  choose floorIdx low using floorAt
  exact ⟨_,g,floorIdx,low⟩

-- Compress the finite set of sampled ordinal values into natural numbers.
noncomputable def orderCode {X : Type} [Fintype X] (f : X → Ordinal.{0}) (x : X) :=
  (Finset.univ.filter (fun y => f y < f x)).card

theorem orderCode_le {X : Type} [Fintype X] {f : X → Ordinal.{0}} {x y : X}
    (h : f x ≤ f y) : orderCode f x ≤ orderCode f y := by
  apply Finset.card_le_card
  intro z hz
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hz).2.trans_le h⟩

theorem orderCode_lt {X : Type} [Fintype X] {f : X → Ordinal.{0}} {x y : X}
    (h : f x < f y) : orderCode f x < orderCode f y := by
  apply Finset.card_lt_card
  constructor
  · intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hz).2.trans h⟩
  · intro sub
    exact lt_irrefl (f x) (Finset.mem_filter.mp (sub
      (Finset.mem_filter.mpr ⟨Finset.mem_univ x,h⟩))).2

-- A finite graph, a set of refuted controls at each vertex, and one
-- natural-valued progress measure per priority and control.
abbrev Diagram (S Q : Type) (k d b : ℕ) :=
  Σ m : ℕ, Fin m × (Fin m → S) × (Fin m → Bool → Fin m) ×
    (Fin m → Control Q k b → Bool) × (Fin m → Control Q k b → Fin (d+1) → ℕ)

variable {S Q O R : Type} {k d b : ℕ} {A : TreeAut S Q O R k d} {t : Tree S}

def graphOf (C : Diagram S Q k d b) : Generator S (Fin C.1) :=
  ⟨C.2.1,C.2.2.1,C.2.2.2.1⟩

def present (C : Diagram S Q k d b) := C.2.2.2.2.1
def labels (C : Diagram S Q k d b) := C.2.2.2.2.2

def Correct (A : TreeAut S Q O R k d) (C : Diagram S Q k d b) :=
  let G := graphOf C
  present C G.init (initial A b) = true ∧
  ∀ i z, present C i z = true → ∀ o, ∃ r,
    let e := A.next (G.readout i) z.1 o r
    let y := childState z.2 e
    let j := G.advance i e.1
    (∀ a, costAfter z.2 e a ≤ b) →
      present C j y = true ∧ Progress e.2.2.1.val (labels C i z) (labels C j y)

instance checkDiagram [Fintype Q] [DecidableEq Q] [Fintype O] [Fintype R]
    (A : TreeAut S Q O R k d) : DecidablePred (Correct (b := b) A) := by
  intro C
  unfold Correct Progress
  dsimp only
  infer_instance

-- Work with finite sets of tables at each graph size. Ordinal sampling
-- uses at most one distinct rank per vertex and control at each priority.
abbrev Compact (S Q : Type) [Fintype Q] (k d b m : ℕ) :=
  Fin m × (Fin m → S) × (Fin m → Bool → Fin m) ×
    (Fin m → Control Q k b → Bool) × (Fin m → Control Q k b → Fin (d+1) →
      Fin (Fintype.card (Fin m × Control Q k b)+1))

def expandGraph [Fintype Q] {m : ℕ} (C : Compact S Q k d b m) : Diagram S Q k d b :=
  ⟨m,C.1,C.2.1,C.2.2.1,C.2.2.2.1,fun i z j => (C.2.2.2.2 i z j).val⟩

-- The enumeration visits only elements of a finite type. Encoding
-- gives a stable order for choosing one of several valid outputs.
def selectFinite {Z : Type} [Fintype Z] [Encodable Z] {p : Z → Prop} [DecidablePred p]
    (h : ∃ z, p z) : {z // p z} :=
  let e : Z ≃ Fin (Fintype.card Z) := Encodable.fintypeEquivFin
  let s := Finset.univ.filter (fun i => p (e.symm i))
  have hs : s.Nonempty := by
    obtain ⟨z,hz⟩ := h
    exact ⟨e z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa using hz⟩⟩
  ⟨e.symm (s.min' hs),(Finset.mem_filter.mp (s.min'_mem hs)).2⟩

set_option maxHeartbeats 1200000 in
theorem fold_tree [Fintype Q] (fail : ¬ D A t b) :
    ∃ m, ∃ C : Compact S Q k d b m, Correct A (expandGraph C) := by
  classical
  obtain ⟨U,root,T,h,close,w⟩ := fixed_defender fail
  obtain ⟨r,hr⟩ := progress_ranks w
  let summary := fun (l : List Bool) (z : Control Q k b) =>
    (if U (l,z) then (0 : ℕ) else 1,r (l,z))
  obtain ⟨m,L,f,low⟩ := finite_floor summary
  have covers : ∀ l z, U (l,z) → U (L (f l),z) := by
    intro l z hz
    have u := (low l z).1
    by_contra bad
    simp [summary,hz,bad] at u
  let G : Generator S (Fin m) := ⟨f [],t ∘ L,fun i a => f (a :: L i)⟩
  let code := fun (j : Fin (d+1)) (u : Fin m × Control Q k b) => r (L u.1,u.2) j
  let C : Compact S Q k d b m :=
    ⟨G.init,G.readout,G.advance,fun i z => decide (U (L i,z)),
      fun i z j => ⟨orderCode (code j) (i,z),Nat.lt_succ_of_le (Finset.card_le_univ _)⟩⟩
  refine ⟨m,C,decide_eq_true (covers _ _ root),?_⟩
  intro i z hz o
  have u : U (L i,z) := of_decide_eq_true hz
  obtain ⟨a,move⟩ := h _ u o
  refine ⟨a,?_⟩
  let e := A.next (t (L i)) z.1 o a
  let l := e.1 :: L i
  let y := childState z.2 e
  dsimp only
  intro safe
  have edge : T (L i,z) e.2.2.1.val (l,y) := move safe
  refine ⟨decide_eq_true (covers l y ?_),?_⟩
  · exact close _ _ _ u e.2.2.1.isLt edge
  intro j even le
  have est := hr _ _ _ u edge j even le
  have down : code j (f l,y) ≤ r (l,y) j := (low l y).2 j
  exact ⟨orderCode_le (f := code j) (x := (f l,y)) (y := (i,z)) (down.trans est.1),
    fun eq => orderCode_lt (f := code j) (x := (f l,y)) (y := (i,z))
      (down.trans_lt (est.2 eq))⟩

end Parity
