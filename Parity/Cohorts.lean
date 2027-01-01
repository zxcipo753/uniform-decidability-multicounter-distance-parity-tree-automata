module
public import Parity.WordTests

@[expose] public section
namespace Parity
open scoped Classical

-- One step in a layered run graph. A break permits a fresh label with
-- no predecessor. The acceptance test demands only finitely many breaks.
structure Flow (X : Type) where
  src : X → Prop
  dst : X → Prop
  edge : X → X → Prop
  hit : X → Prop
  cut : Prop
  srcD : DecidablePred src
  dstD : DecidablePred dst
  edgeD : DecidableRel edge
  hitD : DecidablePred hit
  cutD : Decidable cut

attribute [instance] Flow.srcD Flow.dstD Flow.edgeD Flow.hitD Flow.cutD

variable {X : Type} [Fintype X]

abbrev Age (X : Type) [Fintype X] := X → Fin (Fintype.card X+1)
def unused (X : Type) [Fintype X] : Age X := fun _ => ⟨Fintype.card X,Nat.lt_succ_self _⟩

def origins (a : Age X) (w : Flow X) (y : X) : Finset ℕ :=
  insert (Fintype.card X)
    ((Finset.univ.filter fun x => w.src x ∧ w.edge x y).image fun x => (a x).val)

def senior (a : Age X) (w : Flow X) (y : X) :=
  (origins a w y).min' (by exact ⟨_,Finset.mem_insert_self _ _⟩)

def assigned (a : Age X) (w : Flow X) (y : X) :=
  senior a w y < Fintype.card X ∨ w.hit y

def green (a : Age X) (w : Flow X) :=
  (∃ y, w.dst y) ∧ ∀ y, w.dst y → assigned a w y

-- Renumber the occupied ages in order, keeping their relative order.
def ordinalIndex (f : X → ℕ) (x : X) :=
  ((Finset.univ.image f).filter fun i => i < f x).card

theorem ordinal_bound (f : X → ℕ) (x : X) :
    ordinalIndex f x ≤ f x ∧ ordinalIndex f x < Fintype.card X := by
  refine ⟨?_,?_⟩
  · have le : ((Finset.univ.image f).filter fun i => i < f x) ⊆ Finset.range (f x) :=
      fun i h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2
    simpa only [ordinalIndex,Finset.card_range] using Finset.card_le_card le
  · apply lt_of_lt_of_le _ (Finset.card_image_le (s := Finset.univ) (f := f))
    apply Finset.card_lt_card
    refine ⟨Finset.filter_subset _ _,fun h => ?_⟩
    exact lt_irrefl _ (Finset.mem_filter.mp (h (Finset.mem_image_of_mem f
      (Finset.mem_univ x)))).2

theorem ordinal_inj {f : X → ℕ} {x y : X} (eq : ordinalIndex f x = ordinalIndex f y) :
    f x = f y := by
  have lt : ∀ i j, f i < f j → ordinalIndex f i < ordinalIndex f j := by
    intro i j h
    apply Finset.card_lt_card
    constructor
    · intro k hk
      obtain ⟨m,l⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨m,l.trans h⟩
    · intro r
      exact lt_irrefl _ (Finset.mem_filter.mp (r (Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem f (Finset.mem_univ i),h⟩))).2
  exact le_antisymm (le_of_not_gt fun h => (lt _ _ h).ne eq.symm)
    (le_of_not_gt fun h => (lt _ _ h).ne eq)

instance assignedD (a : Age X) (w : Flow X) (y : X) : Decidable (assigned a w y) := by
  unfold assigned
  infer_instance

instance greenD (a : Age X) (w : Flow X) : Decidable (green a w) := by
  unfold green
  infer_instance

def advanceAge (a : Age X) (w : Flow X) : Age X :=
  fun y => if ¬ w.cut ∧ ¬ green a w ∧ w.dst y ∧ assigned a w y then
    ⟨ordinalIndex (senior a w) y,Nat.lt_succ_of_lt (ordinal_bound _ _).2⟩ else unused X y

def ages (w : ℕ → Flow X) := wordScan (unused X) advanceAge w

variable {a : Age X} {w : Flow X} {x y : X}

theorem senior_le (s : w.src x) (e : w.edge x y) : senior a w y ≤ (a x).val :=
  Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,s,e⟩,rfl⟩))

theorem senior_from (l : senior a w y < Fintype.card X) :
    ∃ x, w.src x ∧ w.edge x y ∧ (a x).val = senior a w y := by
  have m : senior a w y ∈ origins a w y := Finset.min'_mem _ _
  obtain ⟨x,g,e⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp m).resolve_left l.ne)
  exact ⟨x,(Finset.mem_filter.mp g).2.1,(Finset.mem_filter.mp g).2.2,e⟩

theorem age_info (lt : (advanceAge a w y).val < Fintype.card X) :
    (¬ w.cut ∧ ¬ green a w ∧ w.dst y ∧ assigned a w y) ∧
      (advanceAge a w y).val = ordinalIndex (senior a w) y := by
  unfold advanceAge at *
  split at lt <;> rename_i g
  · rw [ite_eq_left g]; exact ⟨g,rfl⟩
  · exact (lt_irrefl _ lt).elim

theorem assigned_age (live : ¬ w.cut) (no : ¬ green a w) (m : w.dst y) (hit : assigned a w y) :
    (advanceAge a w y).val ≤ senior a w y ∧ (advanceAge a w y).val < Fintype.card X := by
  rw [advanceAge,ite_eq_left (And.intro live ⟨no,m,hit⟩)]
  exact ordinal_bound _ _

def childFlow (j : Fin (Fintype.card X)) (a : Age X) (w : Flow X) : Flow X :=
  ⟨fun x => w.src x ∧ (a x).val = j.val,fun y => w.dst y ∧ (advanceAge a w y).val = j.val,
    w.edge,w.hit,w.cut ∨ ∃ y, w.dst y ∧ (advanceAge a w y).val = j.val ∧ senior a w y ≠ j.val,
    fun _ => inferInstance,fun _ => inferInstance,w.edgeD,w.hitD,by infer_instance⟩

theorem age_stable {j : Fin (Fintype.card X)} (live : ¬ w.cut) (s : w.src x)
    (e : w.edge x y) (old : (a x).val = j.val) (new : (advanceAge a w y).val = j.val) :
    ¬ (childFlow j a w).cut := by
  obtain ⟨_,eq⟩ := age_info (new.trans_lt j.isLt)
  have same : senior a w y = j.val :=
    le_antisymm ((senior_le s e).trans old.le) (new.ge.trans (eq.le.trans (ordinal_bound _ _).1))
  rintro (cut|⟨z,_,d,ne⟩)
  · exact live cut
  · have r := (age_info (d.trans_lt j.isLt)).2
    exact ne ((ordinal_inj (r.symm.trans (d.trans (new.symm.trans eq)))).trans same)

end Parity
