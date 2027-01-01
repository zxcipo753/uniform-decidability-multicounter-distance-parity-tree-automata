module
public import Parity.MixedCounters

@[expose] public section
namespace Parity
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1800000
variable {S Q O R : Type} {k d : ℕ} [Fintype S] [DecidableEq S] [Fintype Q] [DecidableEq Q]
    [Fintype O] [DecidableEq O] [Fintype R] [DecidableEq R] [Nonempty R]

def mixedIncluded (A : Mixed S Q O R k d) (i j : ℕ) :=
  includeLevel (saturate A j) (saturate A i) 0 0

def mixedEqual (A : Mixed S Q O R k d) (i j : ℕ) :=
  mixedIncluded A i j && mixedIncluded A j i

def mixedUniversal (A : Mixed S Q O R k d) (n : ℕ) :=
  boundedTree (saturate A n)

theorem mixed_included (A : Mixed S Q O R k d) (i j : ℕ) :
    mixedIncluded A i j = true ↔ ∀ t, mixedLevel A t i → mixedLevel A t j := by
  rw [mixedIncluded,include_level]
  simp only [saturation_exact]

theorem mixed_equal (A : Mixed S Q O R k d) (i j : ℕ) :
    mixedEqual A i j = true ↔ ∀ t, mixedLevel A t i ↔ mixedLevel A t j := by
  rw [mixedEqual,Bool.and_eq_true,mixed_included,mixed_included]
  exact ⟨fun ⟨a,b⟩ t => ⟨a t,b t⟩,fun h => ⟨fun t => (h t).mp,fun t => (h t).mpr⟩⟩

theorem mixed_universal (A : Mixed S Q O R k d) (n : ℕ) :
    mixedUniversal A n = true ↔ ∀ t, mixedLevel A t n := by
  rw [mixedUniversal,uniform_decision]
  simp only [Universal,saturation_exact,exists_const_iff]
  exact ⟨And.right,fun h => ⟨⟨0⟩,h⟩⟩

theorem mixed_stabilization (A : Mixed S Q O R k d) :
    (∃ N, ∀ m ≥ N, ∀ t, mixedLevel A t m ↔ mixedLevel A t N) ↔
      ∃ N, ∀ m, (decide (m < N) || mixedEqual A m N) = true := by
  simp only [Bool.or_eq_true,decide_eq_true_eq,mixed_equal]
  exact exists_congr fun N => forall_congr' fun m =>
    ⟨fun h => or_iff_not_imp_left.mpr fun l => h (Nat.le_of_not_lt l),
     fun h l => h.resolve_left (Nat.not_lt_of_ge l)⟩

theorem mixed_increasing (A : Mixed S Q O R k d) :
    (∀ i t, mixedLevel A t i → mixedLevel A t (i+1)) ↔
      ∀ i, mixedIncluded A i (i+1) = true := by
  simp only [mixed_included]

theorem mixed_uniform (A : Mixed S Q O R k d) :
    (∃ n, ∀ t, mixedLevel A t n) ↔ ∃ n, mixedUniversal A n = true := by
  simp only [mixed_universal]

end Parity
