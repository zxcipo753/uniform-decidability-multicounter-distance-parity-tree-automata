module
public import Parity.Syntax
public import Parity.RunEquivalence

@[expose] public section
namespace Parity

variable {S Q O : Type} {k d : ℕ} [Fintype S] [DecidableEq S] [Fintype Q] [DecidableEq Q]

def decidePositive (A : PositiveAut S Q k d) :=
  if Fintype.card S = 0 then some 0 else uniformWitness (normalize A)

theorem positive_decision (A : PositiveAut S Q k d) :
    (decidePositive A = none ↔ ¬ ∃ n, ∀ t, formulaWin A t n) ∧
    ∀ n, decidePositive A = some n → ∀ t, formulaWin A t n := by
  unfold decidePositive
  simp only [normalize_exact]
  split
  · rename_i empty
    have all : ∀ t, D (normalize A) t 0 :=
      fun t => ((Fintype.card_pos_iff.mpr (show Nonempty S from ⟨t []⟩)).ne' empty).elim
    refine ⟨iff_of_false (by simp) (fun no => no ⟨0,all⟩),?_⟩
    rintro _ e
    obtain rfl := Option.some.inj e
    exact all
  exact uniform_boundedness (normalize A)

theorem nondeterministic_decision [Fintype O] [DecidableEq O] (A : ND S Q O k d) :
    (uniformWitness (alternate A) = none ↔ ¬ ∃ n, ∀ t, NDaccept A t n) ∧
    ∀ n, uniformWitness (alternate A) = some n → ∀ t, NDaccept A t n := by
  simpa only [nd_run] using uniform_boundedness (alternate A)

end Parity
