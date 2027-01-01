module
public import Parity.RoundTransfer
public import Parity.Resume

@[expose] public section
namespace Parity
variable {X Z Q C : Type} {N r m n : ℕ}
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1500000

def goalAt (p : Q) (letter : Z → Letter Q C r) (G : Machine Z) (n : ℕ)
    (w : ℕ → Z × Unit) :=
  reads G (Prod.fst ∘ w) → AcceptFrom (letter ∘ Prod.fst ∘ w) n 0 p 0

def goalRows [DecidableEq (Letter Q C r)] (L : ClassList (Letter Q C r) m) (p : Q)
    (letter : Z → Letter Q C r) (G : Machine Z)
    (w : ℕ → Z × ChoiceRow (Letter Q C r) m) :=
  let a := Prod.snd ∘ w
  (∀ t (j : Fin m), j.val = 0 → (a t).2 j = letter (w t).1) ∧ validRows L a ∧
    StageFair (depthAt a) (stableNumber L) m ∧
    (reads G (Prod.fst ∘ w) → reportCut p (stableNumber L)
      (transmit (fun _ => testsFor []) advanceDevice reportOf a))

variable [Fintype Q] [Fintype C] [DecidableEq (Letter Q C r)]

theorem board_lift (B : Board X Z N) (L : ClassList (Letter Q C r) m) (p : Q)
    (letter : Z → Letter Q C r) (G : Machine Z)
    (positive : ∀ z x y l, (letter z).edge x y l → 0 < l.1.val)
    (win : boardWin B (goalAt p letter G n)) : boardWin B (goalRows L p letter G) := by
  obtain ⟨M,F,h⟩ := win
  let R := Fintype.card Q * (n+1)^Fintype.card C + 3
  let F' : Tactics X Z (ChoiceRow (Letter Q C r) m) (M × Buffers (Letter Q C r)) N :=
    ⟨(F.init,fun _ => []),fun y => F.plan y.1,
      fun y _ z => (⟨_,(cascade_step L R y.2 (letter z)).1⟩,
        fun j => (arrivals L R y.2 (letter z) j.val).1),
      fun y x z => (F.step y.1 x z,tickQueue L R y.2 (letter z))⟩
  refine ⟨_,F',?_⟩
  intro x y z init start sx sy legal
  let w := letter ∘ z
  let a := fun t => F'.extra (y t) (x t) (z t)
  have originalWin := h x (Prod.fst ∘ y) z init (congrArg Prod.fst start) sx
    (fun i => congrArg Prod.fst (sy i)) legal
  have pass := guarded_forward (p := p) (n := n) L R w (by unfold R; omega)
    (fun i => positive _) (reads G z) originalWin
  have eq : ∀ i, (y i).2 = queues L R w i := by
    intro i
    induction i with
    | zero => rw [start]; rfl
    | succ i ih => rw [sy,queues]; change tickQueue L R (y i).2 _ = _; rw [ih]; rfl
  have e : depthAt a = finalStage L R w := by
    funext t
    simp only [depthAt,a,F',eq]; rfl
  have data : Records (queues L R w) (received L R w) a := by
    refine ⟨e.symm ▸ actual_timeline L R w,fun i j => ?_⟩
    simp only [a,F',eq]; rfl
  refine ⟨?_,(row_exact data).mpr ?_,?_,?_⟩
  · intro t j zero
    change (a t).2 j = w t
    rw [← data.2 t j,zero]; rfl
  · rw [e]; exact policy_legal L w (by unfold R; omega)
  · change StageFair (depthAt a) _ _; rw [e]; exact pass.1
  · intro guard
    change reportCut p _ (transmit _ _ _ a)
    rw [same_reports data]
    apply (cut_detected (D := depthAt a) (fun t => (a t).1.isLt) p _).mp
    rw [e]; exact pass.2 guard

variable [Fintype X] [DecidableEq X] [DecidableEq Z] [DecidableEq Q] [DecidableEq C]

def onLeaves (G : Machine Z) := preMachine () (fun _ _ => ()) (fun _ (z : Unit × Z) => z.2) G

def boardSize (X Q C : Type) [Fintype X] [Fintype Q] [DecidableEq Q] [Fintype C] [DecidableEq C]
    (r m : ℕ) (G : Machine Z) :=
  let D := readSignals Q C r m (onLeaves G)
  Fintype.card ((X × InputState Q C r m × D.X) × Recent D.Y)

noncomputable def rowsMachine (B : Board X Z N) (L : ClassList (Letter Q C r) m)
    (p : Q) (letter : Z → Letter Q C r) (G : Machine Z) :=
  preMachine B.init (nextTurn B) (fun x d => ((),resultAt B x d))
    (summaryMachine L p (fun z => letter z.2) (onLeaves G))

omit [DecidableEq Z] in
theorem rows_compiled (B : Board X Z N) (L : ClassList (Letter Q C r) m)
    (p : Q) (letter : Z → Letter Q C r) (G : Machine Z)
    (w : ℕ → Debate N (ChoiceRow (Letter Q C r) m)) :
    reads (rowsMachine B L p letter G) w ↔ projected B (goalRows L p letter G) w := by
  rw [rowsMachine,reads_pre,exact_machine]
  unfold SummaryGame goalRows projected onLeaves
  dsimp only
  rw [reads_pre]
  rfl

theorem board_extract (B : Board X Z N) (L : ClassList (Letter Q C r) m)
    (p : Q) (letter : Z → Letter Q C r) (G : Machine Z)
    (win : boardWin B (goalRows L p letter G)) :
    boardWin B (goalAt p letter G (derivedBound Q C r (boardSize X Q C r m G) m)) := by
  let M := rowsMachine B L p letter G
  let D := compileGame M
  have hw : Reactive (reads M) :=
    (reactive_congr (rows_compiled B L p letter G)).mpr (board_forward _ _ win)
  obtain ⟨u,hu⟩ := (plan_iff (compile_correct M)).mp hw
  let step := playStep D u.2.1
  let out := u.2.1
  let emitRow := fun (s : Memory M) b => resultAt B s.1.1 (b,out s b)
  let stripped := fun (s : Memory M) b => ((out s b).1,())
  have proj : ∀ a, goalRows L p letter G (transmit D.init step emitRow a) := by
    intro a
    let w := fun i => (a i,transmit D.init step out a i)
    have h : projected B (goalRows L p letter G) w :=
      (rows_compiled B L p letter G w).mp (winning_table (compile_correct M) hu a)
    have eq : ∀ i, wordScan B.init (nextTurn B) w i = (wordScan D.init step a i).1.1 := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih => rw [wordScan,ih]; rfl
    unfold projected transmit at h
    simp only [eq] at h
    exact h
  have h := project_graph L (p := p) (letter := fun z => letter z.2)
    (T := fun w => reads G (Prod.snd ∘ w)) D.init step emitRow proj
  refine ⟨_,_,internalize_correct B _ D.init step stripped ?_⟩
  intro a
  let w := fun i => (a i,transmit D.init step stripped a i)
  have eq : ∀ i, wordScan B.init (nextTurn B) w i = (wordScan D.init step a i).1.1 := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [wordScan,ih]; rfl
  change projected B _ w
  unfold projected transmit
  simp only [eq]
  exact h a

theorem round_conditional (B : Board X Z N) (L : ClassList (Letter Q C r) m)
    (p : Q) (letter : Z → Letter Q C r) (G : Machine Z)
    (positive : ∀ z x y l, (letter z).edge x y l → 0 < l.1.val) :
    ((∃ n, boardWin B (goalAt p letter G n)) ↔ boardWin B (goalRows L p letter G)) ∧
    (boardWin B (goalRows L p letter G) →
      boardWin B (goalAt p letter G (derivedBound Q C r (boardSize X Q C r m G) m))) :=
  ⟨⟨fun ⟨_,w⟩ => board_lift B L p letter G positive w,
    fun h => ⟨_,board_extract B L p letter G h⟩⟩,board_extract B L p letter G⟩

end Parity
