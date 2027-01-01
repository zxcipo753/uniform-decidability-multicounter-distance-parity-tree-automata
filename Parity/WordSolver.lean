module
public import Parity.UniformCutoff

@[expose] public section
namespace Parity
variable {A B Q C : Type} {r : ℕ}
  [Fintype Q] [DecidableEq Q] [Fintype C] [DecidableEq C]

def wordMachine (p : Q) (letter : A × B → Letter Q C r)
    (ed : ∀ a x y l, Decidable ((letter a).edge x y l)) (G : Machine (A × B)) :=
  pairMachine G (capMachine p letter ed (wordCutoff Q C r G)) (fun a b => !a || b)

theorem word_machine (p : Q) (letter : A × B → Letter Q C r)
    (ed : ∀ a x y l, Decidable ((letter a).edge x y l)) (G : Machine (A × B)) (w : ℕ → A × B) :
    reads (wordMachine p letter ed G) w ↔ Target p letter (reads G) (wordCutoff Q C r G) w := by
  exact (reads_implies G (capMachine p letter ed (wordCutoff Q C r G)) w).trans
    (imp_congr_right fun _ => fixed_compiled p letter ed _ w)

variable [Fintype A] [DecidableEq A] [Fintype B]

def decideWord (p : Q) (letter : A × B → Letter Q C r)
    (ed : ∀ a x y l, Decidable ((letter a).edge x y l)) (G : Machine (A × B)) :=
  decideGame (wordMachine p letter ed G)

theorem decide_word (p : Q) (letter : A × B → Letter Q C r)
    (ed : ∀ a x y l, Decidable ((letter a).edge x y l)) (G : Machine (A × B))
    (positive : ∀ a x y l, (letter a).edge x y l → 0 < l.1.val) :
    decideWord p letter ed G = true ↔ ∃ n, Reactive (Target p letter (reads G) n) := by
  rw [decideWord,decide_game,reactive_congr (word_machine p letter ed G),word_cutoff p letter G positive]

-- The finite search returns the entire set of winning tables. Every table
-- in that set works with the same, input-computable bound.
theorem word_synthesis (p : Q) (letter : A × B → Letter Q C r)
    (ed : ∀ a x y l, Decidable ((letter a).edge x y l)) (G : Machine (A × B))
    (positive : ∀ a x y l, (letter a).edge x y l → 0 < l.1.val) :
    let M := wordMachine p letter ed G
    let D := compileGame M
    ((winningPlans M).Nonempty ↔ ∃ n, Reactive (Target p letter (reads G) n)) ∧
    ∀ u ∈ winningPlans M, ∀ a, Target p letter (reads G) (wordCutoff Q C r G)
      (fun i => (a i,transmit D.init (playStep D u.2.1) u.2.1 a i)) := by
  intro M D
  constructor
  · rw [← decide_word p letter ed G positive]
    change (winningPlans M).Nonempty ↔ decide ((winningPlans M).Nonempty) = true
    exact decide_eq_true_iff.symm
  intro u mem a
  exact (word_machine p letter ed G _).mp
    (winning_table (compile_correct M) (Finset.mem_filter.mp mem).2 a)

def trueGuard (A : Type) : Machine A :=
  ⟨Unit,Unit,inferInstance,inferInstance,inferInstance,inferInstance,
    (),fun _ _ => (),fun _ _ => (),fun _ => true⟩

end Parity
