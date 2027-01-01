module
public import Parity.Padding
public import Parity.FiniteRightBound

@[expose] public section
namespace Parity
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 2400000
variable {S Q O R Z U V : Type} {k d l e : ℕ}
    [Fintype Q] [DecidableEq Q] [Fintype Z] [DecidableEq Z] [Fintype V]

def separatingCap (_A : TreeAut S Q O R k d) (B : TreeAut S Z U V l e) :=
  comparisonSize (padRight B) (Prod.fst : Ann S Q O R (Slots Q k d) → S)
    (Q × Slots Q k d) (Fin k) (d+1) (classBudget (Q × Slots Q k d) (Fin k) (d+1))

variable [Nonempty V] [Nonempty R]

theorem obstruction_cap (A : TreeAut S Q O R k d) (B : TreeAut S Z U V l e) :
    ¬ PreorderOnTrees A B ↔
      ¬ ∃ n, ∀ t, D B t (separatingCap A B) → D A t n := by
  classical
  refine ⟨fun no => ?_,fun h yes => h ((alternating_sublevels A B).mp yes _)⟩
  have deny : ¬ PreorderOnTrees A (padRight B) := by
    simpa only [PreorderOnTrees,pad_exact] using no
  obtain ⟨L⟩ := budget_order (Q × Slots Q k d) (Fin k) (d+1)
  have win := (compare_game A (padRight B) L (pad_total B)).mpr deny
  have bad := (fixed_right A (padRight B) L (separatingCap A B)).mp
    (right_size _ _ win)
  simpa only [pad_exact] using bad

variable [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
    [Fintype R] [DecidableEq R] [Fintype U] [DecidableEq U] [DecidableEq V]

def dominatesTest (A : TreeAut S Q O R k d) (B : TreeAut S Z U V l e) :=
  relativeDecision A B (separatingCap A B)

theorem dominates_test (A : TreeAut S Q O R k d) (B : TreeAut S Z U V l e) :
    dominatesTest A B = true ↔ PreorderOnTrees A B := by
  rw [dominatesTest,(relative_decision _ _ _).1]
  exact not_iff_not.mp (obstruction_cap A B).symm

theorem correction (A : TreeAut S Q O R k d) (B : TreeAut S Z U V l e)
    (yes : dominatesTest A B = true) (b : ℕ) : ∀ t, D B t b → D A t (relativeCap A B b) :=
  (relative_decision A B b).2 ((relative_decision A B b).1.mpr
    ((alternating_sublevels A B).mp ((dominates_test A B).mp yes) b))

theorem separation_failure (A : TreeAut S Q O R k d) (B : TreeAut S Z U V l e)
    (no : dominatesTest A B = false) (n : ℕ) :
    ¬ ∀ t, D B t (separatingCap A B) → D A t n :=
  fun h => (obstruction_cap A B).mp
    (fun yes => Bool.false_ne_true (no.symm.trans ((dominates_test A B).mpr yes))) ⟨n,h⟩

theorem separating_tree [Encodable S] (A : TreeAut S Q O R k d) (B : TreeAut S Z U V l e)
    (no : dominatesTest A B = false) (n : ℕ) :
    let t := unfoldTree (separateGraph A B (separation_failure A B no n)).2
    D B t (separatingCap A B) ∧ ¬ D A t n :=
  separate_graph_correct A B _

theorem equivalence_test (A : TreeAut S Q O R k d) (B : TreeAut S Z U V l e) :
    (dominatesTest A B && dominatesTest B A) = true ↔
      PreorderOnTrees A B ∧ PreorderOnTrees B A := by
  rw [Bool.and_eq_true,dominates_test,dominates_test]

end Parity
