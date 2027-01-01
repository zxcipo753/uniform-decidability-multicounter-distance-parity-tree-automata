module
public import Parity.CompileGame

@[expose] public section
namespace Parity
variable {X J K : Type}

-- A safety flag, a finite list of Streett pairs, and a family of
-- nondeterministic infinite-word tests with a common start state.
abbrev Signal (X J K : Type) := Bool × (J → Bool × Bool) × (K → BuchiInput X)

def persist : Machine Bool := flash true (· && ·) (fun b _ => b)

theorem reads_persist (w : ℕ → Bool) : reads persist w ↔ ∀ i, w i = true := by
  rw [persist,reads_flash]
  have all : ∀ t, wordScan true (· && ·) w t = true ↔ ∀ i < t, w i = true := by
    intro t
    induction t with
    | zero => simp [wordScan]
    | succ t ih =>
      rw [wordScan,Bool.and_eq_true,ih]
      exact ⟨fun ⟨left,last⟩ i l => if e : i = t then e.symm ▸ last else left i (by omega),
        fun h => ⟨fun i l => h i (by omega),h t (by omega)⟩⟩
  constructor
  · intro h i
    obtain ⟨j,l,hj⟩ := h (i+1)
    exact (all j).mp hj i l
  · exact fun g i => ⟨i,le_rfl,(all i).mpr (fun j _ => g j)⟩

def streetFailure : Machine (Bool × Bool) :=
  pairMachine (flash () (fun _ _ => ()) (fun _ a => a.2))
    (flash () (fun _ _ => ()) (fun _ a => a.1)) (fun a b => !a && b)

theorem reads_failure (w : ℕ → Bool × Bool) :
    reads streetFailure w ↔ ¬ Often (fun i => (w i).2 = true) ∧ Often (fun i => (w i).1 = true) := by
  rw [streetFailure,reads_diff,reads_flash,reads_flash]

variable [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

def signalMachine (x : X) (J K : Type) [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] :
    Machine (Signal X J K) :=
  pairMachine (someMachine (fun j s => s.2.1 j) streetFailure)
    (pairMachine (preMachine () (fun _ _ => ()) (fun _ s => s.1) persist)
      (someMachine (fun k s => s.2.2 k) (buchiMachine x)) (· && ·)) (fun a b => !a && b)

theorem reads_inter {A : Type} (M N : Machine A) (w : ℕ → A) :
    reads (pairMachine M N (· && ·)) w ↔ reads M w ∧ reads N w := by
  rw [reads_pair]
  simp only [Bool.and_eq_true,reads]

theorem signal_correct (x : X) (w : ℕ → Signal X J K) :
    reads (signalMachine x J K) w ↔
    (∀ j, Often (fun i => ((w i).2.1 j).1 = true) →
      Often (fun i => ((w i).2.1 j).2 = true)) ∧
    (∀ i, (w i).1 = true) ∧ ∃ k, reads (buchiMachine x) (fun i => (w i).2.2 k) := by
  rw [signalMachine,reads_diff,reads_inter,reads_pre,reads_persist,reads_some,reads_some]
  apply and_congr _ Iff.rfl
  simp only [reads_failure,Function.comp_apply]
  exact ⟨fun h j a => Classical.byContradiction fun b => h ⟨j,b,a⟩,
    fun h ⟨j,b,a⟩ => b (h j a)⟩

end Parity
