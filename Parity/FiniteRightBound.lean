module
public import Parity.CompareGame

@[expose] public section
namespace Parity
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 2200000

variable {A S Q C Z J U V X Y : Type} {r m k d : ℕ}

theorem finite_first_machine (P : (ℕ → X × Y) → Prop) (M : Machine (X × Y))
    (eq : ∀ w, reads M w ↔ ¬ P w) (win : startsFirst P) :
    ∃ (step : Memory M → Y → Memory M) (out : Memory M → X),
      ∀ u, P (fun i => (out (wordScan (compileGame M).init step u i),u i)) := by
  let G := compileGame M
  have no : ¬ Reactive (reads M) := fun h =>
    builder_disjoint win ((reactive_congr eq).mp h)
  obtain ⟨p,hp⟩ := (solve_rounds G).resolve_right
    (mt (plan_iff (compile_correct M)).mpr no)
  let step := fun x b => (G.step x (p.2.1 x) b).1
  refine ⟨step,p.2.1,fun u => ?_⟩
  let x := wordScan G.init step u
  exact by_contra fun bad => plan_sound hp x (p.2.1 ∘ x) u rfl (fun _ => rfl) (fun _ => rfl)
    ((compile_correct M _ _ x rfl (fun _ => rfl)).mp ((eq _).mpr bad))

abbrev FinalMove (A Z U V Q C : Type) (r m k d : ℕ) :=
  JointMove A Z (RightSlots m k d) U V Q C r m

variable [Fintype Q] [DecidableEq Q] [Fintype C] [DecidableEq C]
  [Fintype Z] [DecidableEq Z] [Fintype V]

def publicTest (k d m : ℕ) (f : Finset (Joint (Fin m) k d) → Bool) :
    Machine (Joint (Fin m) k d) :=
  ⟨Unit,Joint (Fin m) k d,inferInstance,inferInstance,inferInstance,inferInstance,
    (),fun _ _ => (),fun _ => id,f⟩

def traceCriterion (B : TreeAut S Z U V k d) (label : A → S) (m : ℕ)
    (f : Finset (Joint (Fin m) k d) → Bool) (Q C : Type) (r : ℕ) :
    Machine (FinalMove A Z U V Q C r m k d) :=
  allTraceMachine (B.start,(none : RightSlots m k d))
    (fun w => matching B (label w.1.1) w.1.2 w.2.1)
    (fun w => matchDecision B (label w.1.1) w.1.2 w.2.1)
    (fun w => w.2.2.1) (publicTest k d m f)

def variableEdge (B : TreeAut S Z U V k d) (label : A → S) (m : ℕ)
    (Q C : Type) (r : ℕ) :
    let M := notMachine (publicTest k d m (fun _ => false))
    ((Finset (Joint (Fin m) k d) → Bool) × FinalMove A Z U V Q C r m k d) →
      ((Z × RightSlots m k d) × Memory M) → ((Z × RightSlots m k d) × Memory M) →
      Fin (levelsOf M + 1) → Prop :=
  fun w => indirectMove (fun b : FinalMove A Z U V Q C r m k d =>
    matching B (label b.1.1) b.1.2 b.2.1) (fun b => b.2.2.1)
    (notMachine (publicTest k d m w.1)) w.2

-- Put the recurrence table in the input of the path test. All choices
-- of that table now use exactly the same underlying parity automaton.
def lastTest (B : TreeAut S Z U V k d) (label : A → S) (m : ℕ)
    (f : Finset (Joint (Fin m) k d) → Bool) (Q C : Type) (r : ℕ) :
    Machine (FinalMove A Z U V Q C r m k d) :=
  let N := fun h => notMachine (publicTest k d m h)
  let M := N (fun _ => false)
  let move := variableEdge B label m Q C r
  let initial := ((B.start,(none : RightSlots m k d)),(compileGame M).init)
  let test := parityMachine initial move (by
    intro w x y j
    unfold move variableEdge indirectMove
    unfold matching
    dsimp only
    infer_instance)
  preMachine () (fun _ _ => ()) (fun _ a => (f,a)) (notMachine test)

theorem last_test (B : TreeAut S Z U V k d) (label : A → S) (m : ℕ)
    (f : Finset (Joint (Fin m) k d) → Bool) (Q C : Type) (r : ℕ)
    (w : ℕ → FinalMove A Z U V Q C r m k d) :
    reads (lastTest B label m f Q C r) w ↔ reads (traceCriterion B label m f Q C r) w := by
  rw [lastTest,reads_pre,reads_not,machine_parity,traceCriterion,allTraceMachine,reads_not,machine_parity]
  rfl

-- The memory type depends on the alphabet sizes alone. The legality
-- predicate and acceptance sets are arguments of this constructor.
def inspectorMachine (B : TreeAut S Z U V k d) (label : A → S) (m : ℕ)
    (f : Finset (Joint (Fin m) k d) → Bool)
    (s : InputState Q C r m)
    (step : InputState Q C r m → FinalMove A Z U V Q C r m k d → InputState Q C r m)
    (send : InputState Q C r m → FinalMove A Z U V Q C r m k d →
      Double A Z (RightSlots m k d) U V × PublicSymbol Q C r m) :=
  let legal := preMachine s step (fun x a => (send x a).2.1) persist
  let cut := preMachine s step send (readSignals Q C r m (trueGuard _))
  pairMachine legal (pairMachine (lastTest B label m f Q C r) cut
    (fun a b => !a || b)) (· && ·)

def comparisonSize (B : TreeAut S Z U V k d) (label : A → S) (Q C : Type)
    [Fintype Q] [DecidableEq Q] [Fintype C] [DecidableEq C] (r m : ℕ) :=
  let s : InputState Q C r m := (fun _ => testsFor [],fun _ => false)
  let M := inspectorMachine B label m (fun _ => false) s (fun t _ => t)
    (fun _ w => (original w,false,fun _ => (false,false),
      fun _ => (fun _ _ => false,fun _ => false)))
  Fintype.card ((Memory M × Device (BitLetter Q C r) m) × Z × RightSlots m k d)

variable [DecidableEq (Letter Q C r)]
open scoped Classical

noncomputable def inspectGame (G : LeftGame A S Q C r m) (B : TreeAut S Z U V k d) :=
  inspectorMachine B G.label m (fun s => decide (rightTest (stableNumber G.order) m Fin.val s))
    (initialDevice Q C r m) feed (signals G.order G.start (duplex G))

theorem inspect_exact (G : LeftGame A S Q C r m) (B : TreeAut S Z U V k d)
    (w : ℕ → FinalMove A Z U V Q C r m k d) :
    reads (inspectGame G B) w ↔
      ¬ extendedGoal G B (none : RightSlots m k d) (freeGoal G) w := by
  rw [inspectGame,inspectorMachine,reads_inter,reads_implies,last_test,traceCriterion,reads_traces]
  let j := (none : RightSlots m k d)
  have t : ∀ (a : ℕ → Symbol k d),
      reads (publicTest k d m (fun s => decide (rightTest (stableNumber G.order) m Fin.val s)))
        (fun i => (a i,(w i).2.2.1)) ↔ freeGoal G a (fun i => (w i).2.2.1) := by
    intro a
    apply Iff.trans decide_eq_true_iff
    exact joint_test a (fun i => (w i).2.2.1)
  simp only [t]
  rw [reads_pre,reads_persist]
  let H := trueGuard (Double A Z (RightSlots m k d) U V)
  let send := signals G.order G.start (duplex (Z := Z) (J := RightSlots m k d) (U := U) (V := V) G)
  have leg : (∀ i, (transmit (initialDevice Q C r m) feed (fun x a => (send x a).2.1) w i)
      = true) ↔ legalReactions G w := by
    apply forall_congr'
    intro i
    simp only [send,transmit,signals,decide_eq_true_eq,(signal_state w i).1]
    rfl
  rw [leg]
  change legalReactions G w ∧ ((∀ a, followsRight G B j w a → freeGoal G a
    (fun i => (w i).2.2.1)) → reads (summaryMachine G.order G.start (duplex G) H) w) ↔ _
  rw [exact_machine]
  unfold extendedGoal
  constructor
  · rintro ⟨legal,h⟩ bad
    obtain ⟨no,ok⟩ := bad legal
    exact no (h ok).2.2.1 ((h ok).2.2.2 rfl)
  intro bad
  have legal : legalReactions G w := by_contra fun no => bad (fun l => (no l).elim)
  refine ⟨legal,fun ok => ⟨fun i => (legal i).1,fun i => (legal i).2,?_,?_⟩⟩
  · exact by_contra fun no => bad (fun _ => ⟨fun f => (no f).elim,ok⟩)
  exact fun _ => by_contra fun no => bad (fun _ => ⟨fun _ => no,ok⟩)

omit [DecidableEq Z] [Fintype V] in
theorem bounded_memory (G : LeftGame A S Q C r m) (B : TreeAut S Z U V k d)
    (M : Machine (FinalMove A Z U V Q C r m k d))
    (eq : ∀ w, reads M w ↔ ¬ extendedGoal G B (none : RightSlots m k d) (freeGoal G) w)
    (h : qualitativeBuilder G B) :
    cappedBuilder G B (Fintype.card ((Memory M × Device (BitLetter Q C r) m) × Z × RightSlots m k d)) := by
  obtain ⟨step,out,ok⟩ := finite_first_machine _ M eq h
  let E := deviceEquiv m (asBinary Q C r)
  let _ := Fintype.ofEquiv _ E.symm
  let equiv := Equiv.prodCongr (Equiv.prodCongr (Equiv.refl (Memory M)) E)
    (Equiv.refl (Z × RightSlots m k d))
  rw [← Fintype.card_congr equiv]
  exact add_copies (finite_cap ok)

theorem right_size (G : LeftGame A S Q C r m) (B : TreeAut S Z U V k d)
    (h : qualitativeBuilder G B) :
    cappedBuilder G B (comparisonSize B G.label Q C r m) := by
  exact bounded_memory G B (inspectGame G B) (inspect_exact G B) h

end Parity
