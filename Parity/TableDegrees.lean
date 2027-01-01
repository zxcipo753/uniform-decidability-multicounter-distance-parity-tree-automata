module
public import Parity.EncodedReductions
@[expose] public section
namespace Parity
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 65536

theorem alternating_stabilization :
    completeTwo (altProblem (readTable 2)) ∧
    ∀ L, SigmaTwoSet L → ∃ g : ℕ → ℕ, Primrec g ∧ ∀ n,
      (L n ↔ altProblem (readTable 2) (g n)) ∧ singlePair (readTable 2 (g n)) ∧
      increasingLevels (machineAt 2 (g n)) ∧ properLevels (machineAt 2 (g n)) := by
  have lower := fun L => @alt_hard (readTable 2) L (standard_decoder 2)
  refine ⟨⟨alt_upper (read_prim 2),fun L h => ?_⟩,lower⟩
  obtain ⟨g,p,e⟩ := lower L h
  exact ⟨g,p.to_comp,fun n => (e n).1⟩

theorem nondeterministic_universality :
    completeOne (ndProblem (readTable 2)) ∧
    (∀ L, SigmaOneSet L → ∃ g : ℕ → ℕ, Primrec g ∧ ∀ n,
      (L n ↔ ndProblem (readTable 2) (g n)) ∧ singlePair (readTable 2 (g n)) ∧
      byDirection (readTable 2 (g n)) ∧ increasingLevels (machineAt 2 (g n)) ∧
      fullLevels (machineAt 2 (g n))) ∧
    ∃ m j, RegularLanguage (cylinder m j) ∧ (∃ t, t ∈ cylinder m j) ∧
      (∃ t, t ∉ cylinder m j) ∧ ¬ ∃ D : ℕ → Prop, ComputablePred D ∧
        ∀ n, taggedInputs m j (readTable 2 n) → (D n ↔ eventuallyFixed (machineAt 2 n)) := by
  have lower := fun L => @nd_hard (readTable 2) L (standard_decoder 2)
  refine ⟨⟨nd_upper (read_prim 2),fun L h => ?_⟩,lower,tagged_undecidable (standard_decoder 2)⟩
  obtain ⟨g,p,e⟩ := lower L h
  exact ⟨g,p.to_comp,fun n => (e n).1⟩

theorem nondeterministic_stabilization :
    completeTwo (pairProblem (readTable 4)) ∧
    ∀ L, SigmaTwoSet L → ∃ g : ℕ → ℕ, Primrec g ∧ ∀ n,
      (L n ↔ pairProblem (readTable 4) (g n)) ∧ twoPair (readTable 4 (g n)) ∧
      increasingLevels (machineAt 4 (g n)) ∧ properLevels (machineAt 4 (g n)) := by
  have lower := fun L => @pair_hard (readTable 4) L (standard_decoder 4)
  refine ⟨⟨pair_upper (read_prim 4),fun L h => ?_⟩,lower⟩
  obtain ⟨g,p,e⟩ := lower L h
  exact ⟨g,p.to_comp,fun n => (e n).1⟩

end Parity
