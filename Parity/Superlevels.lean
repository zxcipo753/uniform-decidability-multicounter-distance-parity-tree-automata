module
public import Parity.ExactCutoff

@[expose] public section
namespace Parity
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 65536

variable {S Q O R Z U V : Type} {k d e : ℕ}

def sStrict (A : Mixed S Q O R k d) := mixedLevel (unitSign true A)

def sInclusive (A : Mixed S Q O R k d) (t : Tree S) : ℕ → Prop
  | 0 => True
  | n+1 => sStrict A t n

theorem complement_stable (A : Mixed S Q O R k d) (C : Set (Tree S)) (n : ℕ) :
    constantFrom (sublevel (.dualS A)) C n ↔ constantFrom (sStrict A) C n := by
  unfold constantFrom
  simp only [sublevel,sStrict,not_iff_not]

theorem shift_stable (A : Mixed S Q O R k d) (C : Set (Tree S)) (n : ℕ) :
    constantFrom (sInclusive A) C (n+1) ↔ constantFrom (sStrict A) C n := by
  constructor
  · exact fun h m l => h (m+1) (Nat.succ_le_succ l)
  intro h m l
  cases m with
  | zero => omega
  | succ m => exact h m (Nat.le_of_succ_le_succ l)

theorem zero_stable (A : Mixed S Q O R k d) (C : Set (Tree S)) :
    constantFrom (sInclusive A) C 0 ↔
      constantFrom (sStrict A) C 0 ∧ ∀ t ∈ C, sStrict A t 0 := by
  constructor
  · intro h
    have all : ∀ n, ∀ t ∈ C, sStrict A t n :=
      fun n t c => (h (n+1) (Nat.zero_le _) t c).mpr trivial
    exact ⟨fun m _ t c => iff_of_true (all m t c) (all 0 t c),all 0⟩
  rintro ⟨h,all⟩ (_|m) _ t c
  · rfl
  exact iff_of_true ((h m (Nat.zero_le _) t c).mpr (all t c)) trivial

variable [Fintype Q] [DecidableEq Q] [Fintype O] [DecidableEq O] [Nonempty O]
  [Fintype R] [DecidableEq R] [Nonempty R] [Fintype S] [DecidableEq S]
  [Fintype Z] [DecidableEq Z] [Fintype U] [DecidableEq U] [Nonempty U]
  [Fintype V] [DecidableEq V] [Nonempty V]

def strictLimit (A : Mixed S Q O R k d) (B : TreeAut S Z U V 0 e) :=
  bothAut B (flipAut (commonAut (.dualS A) B))

theorem strict_cutoff (A : Mixed S Q O R k d) (B : TreeAut S Z U V 0 e) :
    (firstCutoff (.dualS A) B = none ↔ ¬ ∃ n, constantFrom (sStrict A) (domain B) n) ∧
    ∀ n, firstCutoff (.dualS A) B = some n →
      IsLeast {j | constantFrom (sStrict A) (domain B) j} n ∧
      ∀ m ≥ n, ∀ t, (t ∈ domain B ∧ sStrict A t m ↔ D (strictLimit A B) t 0) := by
  have main := first_cutoff (.dualS A) B
  simp only [complement_stable] at main
  refine ⟨main.1,fun n h => ⟨(main.2 n h).1,?_⟩⟩
  intro m l t
  have same := (main.2 n h).2 m l t
  have exactLimit : D (strictLimit A B) t 0 ↔
      t ∈ domain B ∧ ¬ D (commonAut (.dualS A) B) t 0 :=
    (both_exact B (flipAut (commonAut (.dualS A) B)) t).trans
      (and_congr_right fun _ => flip_exact (commonAut (.dualS A) B) t)
  refine Iff.trans ?_ exactLimit.symm
  exact and_congr_right fun c =>
    ⟨fun yes bad => (same.mpr bad).2 yes,fun no => by_contra fun neg => no (same.mp ⟨c,neg⟩)⟩

def inclusiveTest (A : Mixed S Q O R k d) (B : TreeAut S Z U V 0 e) : ℕ → Bool
  | 0 => stableAtTest (.dualS A) B 0 && includeLevel (saturate (unitSign true A) 0) B 0 0
  | n+1 => stableAtTest (.dualS A) B n

theorem inclusive_test (A : Mixed S Q O R k d) (B : TreeAut S Z U V 0 e) (n : ℕ) :
    inclusiveTest A B n = true ↔ constantFrom (sInclusive A) (domain B) n := by
  cases n with
  | zero =>
    rw [inclusiveTest,Bool.and_eq_true,stable_at_test,complement_stable,include_level,zero_stable]
    simp only [saturation_exact]
    rfl
  | succ n => rw [inclusiveTest,stable_at_test,complement_stable,shift_stable]

theorem can_shift (A : Mixed S Q O R k d) (B : TreeAut S Z U V 0 e) :
    stabilizesTest (chargeAut (.dualS A)).aut B = true ↔ ∃ n, inclusiveTest A B n = true := by
  rw [can_stabilize]
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n+1,h⟩
  rintro ⟨_|n,h⟩
  · rw [inclusiveTest,Bool.and_eq_true] at h
    exact ⟨0,h.1⟩
  exact ⟨n,h⟩

def inclusiveCutoff (A : Mixed S Q O R k d) (B : TreeAut S Z U V 0 e) :=
  minimumTest _ _ (can_shift A B)

theorem inclusive_cutoff (A : Mixed S Q O R k d) (B : TreeAut S Z U V 0 e) :
    (inclusiveCutoff A B = none ↔ ¬ ∃ n, constantFrom (sInclusive A) (domain B) n) ∧
    ∀ n, inclusiveCutoff A B = some n →
      IsLeast {j | constantFrom (sInclusive A) (domain B) j} n ∧
      ∀ m ≥ n, ∀ t, (t ∈ domain B ∧ sInclusive A t m ↔ D (strictLimit A B) t 0) := by
  have spec := minimum_test (can_shift A B) (inclusive_test A B)
  refine ⟨spec.1,fun n h => ⟨spec.2 n h,?_⟩⟩
  have c : constantFrom (sInclusive A) (domain B) n := (spec.2 n h).1
  have stable : constantFrom (sStrict A) (domain B) n := by
    apply (shift_stable A _ n).mp
    exact fun m l t a => (c m (by omega) t a).trans (c _ (by omega) t a).symm
  cases q : firstCutoff (.dualS A) B with
  | none => exact ((strict_cutoff A B).1.mp q ⟨n,stable⟩).elim
  | some j =>
    obtain ⟨least,lim⟩ := (strict_cutoff A B).2 j q
    intro m l t
    rw [← lim m (le_trans (least.2 stable) l) t]
    exact and_congr_right fun a => (c m l t a).trans (c (m+1) (by omega) t a).symm

end Parity
