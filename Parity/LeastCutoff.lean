module
public import Parity.Intersection

@[expose] public section
namespace Parity
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1600000
variable {S Q O R Z U V : Type} {k d e : ℕ}

def limitAut (A : TreeAut S Q O R k d) (B : TreeAut S Z U V 0 e) :=
  bothAut B (envAutomaton A)

theorem limit_exact [Nonempty R] [Nonempty V] (A : TreeAut S Q O R k d)
    (B : TreeAut S Z U V 0 e) (t : Tree S) :
    D (limitAut A B) t 0 ↔ t ∈ domain B ∧ Env A t := by
  rw [limitAut,both_exact,watch_iff]; rfl

variable [Fintype S] [DecidableEq S] [Fintype Q] [DecidableEq Q] [Fintype O] [DecidableEq O]
    [Fintype R] [DecidableEq R] [Fintype Z] [DecidableEq Z] [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] [Nonempty O] [Nonempty R] [Nonempty U] [Nonempty V]

def cutoffTest (A : TreeAut S Q O R k d) (B : TreeAut S Z U V 0 e) (n : ℕ) :=
  includeLevel A (limitAut A B) n 0

def stabilizesTest (A : TreeAut S Q O R k d) (B : TreeAut S Z U V 0 e) :=
  relativeDecision A (limitAut A B) 0

theorem cutoff_test (A : TreeAut S Q O R k d) (B : TreeAut S Z U V 0 e) (n : ℕ) :
    cutoffTest A B n = true ↔ Steady A (domain B) n := by
  rw [cutoffTest,include_level,cutoff_iff A (domain_regular B)]
  simp only [limit_exact]
  rfl

omit [Nonempty O] [Nonempty U] in
theorem stabilized_test (A : TreeAut S Q O R k d) (B : TreeAut S Z U V 0 e) :
    stabilizesTest A B = true ↔ ∃ n, cutoffTest A B n = true := by
  rw [stabilizesTest,(relative_decision _ _ _).1]
  exact exists_congr fun n => (include_level A (limitAut A B) n 0).symm

def minimumTest (decision : Bool) (test : ℕ → Bool)
    (spec : decision = true ↔ ∃ n, test n = true) : Option ℕ :=
  if h : decision = true then some (Nat.find (spec.mp h)) else none

omit [Fintype S] [DecidableEq S] [Fintype Q] [DecidableEq Q] [Fintype O] [DecidableEq O]
    [Fintype R] [DecidableEq R] [Fintype Z] [DecidableEq Z] [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] [Nonempty O] [Nonempty R] [Nonempty U] [Nonempty V] in
theorem minimum_test {decision : Bool} {test : ℕ → Bool}
    (spec : decision = true ↔ ∃ n, test n = true) {P : ℕ → Prop}
    (exactTest : ∀ n, test n = true ↔ P n) :
    (minimumTest decision test spec = none ↔ ¬ ∃ n, P n) ∧
      ∀ n, minimumTest decision test spec = some n → IsLeast {j | P j} n := by
  have eq := spec.trans (exists_congr exactTest)
  constructor
  · rw [← eq]; simp [minimumTest]
  intro n h
  unfold minimumTest at h
  split at h
  · rename_i yes
    obtain rfl := Option.some.inj h
    exact ⟨(exactTest _).mp (Nat.find_spec (spec.mp yes)),fun j v =>
      Nat.find_min' (spec.mp yes) ((exactTest j).mpr v)⟩
  contradiction

def leastCutoff (A : TreeAut S Q O R k d) (B : TreeAut S Z U V 0 e) : Option ℕ :=
  minimumTest (stabilizesTest A B) (cutoffTest A B) (stabilized_test A B)

theorem least_cutoff (A : TreeAut S Q O R k d) (B : TreeAut S Z U V 0 e) :
    (leastCutoff A B = none ↔ ¬ ∃ n, Steady A (domain B) n) ∧
    ∀ n, leastCutoff A B = some n →
      IsLeast {j | Steady A (domain B) j} n ∧
      ∀ m ≥ n, ∀ t, (t ∈ domain B ∧ D A t m ↔ D (limitAut A B) t 0) := by
  have spec := minimum_test (stabilized_test A B) (cutoff_test A B)
  refine ⟨spec.1,fun n h => ⟨spec.2 n h,?_⟩⟩
  have ok : Steady A (domain B) n := (spec.2 n h).1
  intro m l t
  rw [limit_exact]
  exact Set.ext_iff.mp ((ok m l).trans (limit_language A (domain_regular B) ok)) t

theorem rejected_cutoff [Encodable S] (A : TreeAut S Q O R k d)
    (B : TreeAut S Z U V 0 e) (no : leastCutoff A B = none) (n : ℕ) :
    let bad : ¬ Steady A (domain B) n := fun h => (least_cutoff A B).1.mp no ⟨n,h⟩
    let t := unfoldTree (aboveCutoff A B n bad).2
    t ∈ domain B ∧ FiniteCost A t ∧ ¬ D A t n :=
  above_cutoff_correct A B n _

end Parity
