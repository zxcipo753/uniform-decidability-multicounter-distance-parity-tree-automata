module
public import Parity.RoundSummary

@[expose] public section
namespace Parity
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1500000

variable {X Z Q C : Type} {N r : ℕ}
  [Fintype X] [DecidableEq X] [DecidableEq Z] [Fintype Q] [DecidableEq Q]
  [Fintype C] [DecidableEq C]

def boardCap (X Q C : Type) [Fintype X] [Fintype Q] [DecidableEq Q] [Fintype C] [DecidableEq C]
    (r : ℕ) (G : Machine Z) :=
  let m := classBudget Q C r
  derivedBound Q C r (boardSize X Q C r m G) m

theorem board_cutoff (B : Board X Z N) (p : Q) (letter : Z → Letter Q C r) (G : Machine Z)
    (positive : ∀ z x y l, (letter z).edge x y l → 0 < l.1.val) :
    (∃ n, boardWin B (goalAt p letter G n)) ↔
      boardWin B (goalAt p letter G (boardCap X Q C r G)) := by
  classical
  obtain ⟨L⟩ := budget_order Q C r
  have h := round_conditional B L p letter G positive
  exact ⟨h.2 ∘ h.1.mp,fun w => ⟨_,w⟩⟩

def boardMachine (B : Board X Z N) (p : Q) (letter : Z → Letter Q C r)
    (ed : ∀ z x y l, Decidable ((letter z).edge x y l)) (G : Machine Z) :
    Machine (Debate N Unit) :=
  preMachine B.init (nextTurn B) (fun x d => (resultAt B x d).1)
    (pairMachine G (capMachine p letter ed (boardCap X Q C r G)) (fun a b => !a || b))

omit [DecidableEq Z] in
theorem board_compiled (B : Board X Z N) (p : Q) (letter : Z → Letter Q C r)
    (ed : ∀ z x y l, Decidable ((letter z).edge x y l)) (G : Machine Z)
    (w : ℕ → Debate N Unit) :
    reads (boardMachine B p letter ed G) w ↔
      projected B (goalAt p letter G (boardCap X Q C r G)) w := by
  rw [boardMachine,reads_pre,reads_implies,fixed_compiled]
  rfl

def solveBoard (B : Board X Z N) (p : Q) (letter : Z → Letter Q C r)
    (ed : ∀ z x y l, Decidable ((letter z).edge x y l)) (G : Machine Z) :=
  decideGame (boardMachine B p letter ed G)

theorem solve_board (B : Board X Z N) (p : Q) (letter : Z → Letter Q C r)
    (ed : ∀ z x y l, Decidable ((letter z).edge x y l)) (G : Machine Z)
    (positive : ∀ z x y l, (letter z).edge x y l → 0 < l.1.val) :
    solveBoard B p letter ed G = true ↔ ∃ n, boardWin B (goalAt p letter G n) := by
  rw [solveBoard,decide_game,reactive_congr (board_compiled B p letter ed G),
    board_cutoff B p letter G positive,board_iff]

def boardController (B : Board X Z N) (M : Machine (Debate N Unit))
    (u : Plan (Memory M) (TurnPlan N → TurnPlan N × Unit) (levelsOf M+1)) :=
  internalize B (compileGame M).init (playStep (compileGame M) u.2.1) u.2.1

theorem board_synthesis (B : Board X Z N) (p : Q) (letter : Z → Letter Q C r)
    (ed : ∀ z x y l, Decidable ((letter z).edge x y l)) (G : Machine Z)
    (positive : ∀ z x y l, (letter z).edge x y l → 0 < l.1.val) :
    let M := boardMachine B p letter ed G
    ((winningPlans M).Nonempty ↔ ∃ n, boardWin B (goalAt p letter G n)) ∧
    ∀ u ∈ winningPlans M, implementsPlay B (boardController B M u)
      (goalAt p letter G (boardCap X Q C r G)) := by
  intro M
  constructor
  · rw [← solve_board B p letter ed G positive]
    exact decide_eq_true_iff.symm
  intro u mem
  apply internalize_correct
  intro a
  exact (board_compiled B p letter ed G _).mp
    (winning_table (compile_correct M) (Finset.mem_filter.mp mem).2 a)

theorem word_game (B : Board X Z N) (p : Q) (letter : Z → Letter Q C r)
    (ed : ∀ z x y l, Decidable ((letter z).edge x y l))
    (positive : ∀ z x y l, (letter z).edge x y l → 0 < l.1.val) :
    let M := boardMachine B p letter ed (trueGuard Z)
    ((winningPlans M).Nonempty ↔ ∃ n, boardWin B
      (fun w : ℕ → Z × Unit => AcceptFrom (letter ∘ Prod.fst ∘ w) n 0 p 0)) ∧
    ∀ u ∈ winningPlans M, implementsPlay B (boardController B M u)
      (fun w => AcceptFrom (letter ∘ Prod.fst ∘ w) (boardCap X Q C r (trueGuard Z)) 0 p 0) := by
  have eq : ∀ n, goalAt p letter (trueGuard Z) n =
      fun w => AcceptFrom (letter ∘ Prod.fst ∘ w) n 0 p 0 := by
    intro n
    funext w
    exact propext ⟨fun g => g rfl,fun h _ => h⟩
  simpa only [eq] using board_synthesis B p letter ed (trueGuard Z) positive

end Parity
