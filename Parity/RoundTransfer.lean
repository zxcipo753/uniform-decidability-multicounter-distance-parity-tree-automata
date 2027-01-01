module
public import Parity.FiniteTurn
public import Parity.Folding
public import Parity.WordSolver

@[expose] public section
namespace Parity

-- A round may have any finite pattern of owners. Z can retain the whole
-- path through the round, with a distinct label at each leaf.
structure Board (X Z : Type) (N : ℕ) where
  init : X
  tree : X → Turn Z
  step : X → Z → X
  size : ∀ x, span (tree x) ≤ N

structure Tactics (X Z Y M : Type) (N : ℕ) where
  init : M
  plan : M → X → TurnPlan N
  extra : M → X → Z → Y
  step : M → X → Z → M

variable {X Z Y M : Type} {N : ℕ}
abbrev Debate (N : ℕ) (Y : Type) := TurnPlan N × TurnPlan N × Y

def implementsPlay (B : Board X Z N) (F : Tactics X Z Y M N) (P : (ℕ → Z × Y) → Prop) :=
  ∀ (x : ℕ → X) (m : ℕ → M) (z : ℕ → Z),
    x 0 = B.init → m 0 = F.init →
    (∀ i, x (i+1) = B.step (x i) (z i)) →
    (∀ i, m (i+1) = F.step (m i) (x i) (z i)) →
    (∀ i, ∃ b, z i = playTurn (B.tree (x i)) (F.plan (m i) (x i)) b) →
    P (fun i => (z i,F.extra (m i) (x i) (z i)))

def boardWin (B : Board X Z N) (P : (ℕ → Z × Y) → Prop) :=
  ∃ (M : Type) (F : Tactics X Z Y M N), implementsPlay B F P

def resultAt (B : Board X Z N) (x : X) (d : Debate N Y) :=
  (playTurn (B.tree x) d.2.1 d.1,d.2.2)

def nextTurn (B : Board X Z N) (x : X) (d : Debate N Y) :=
  B.step x (resultAt B x d).1

def projected (B : Board X Z N) (P : (ℕ → Z × Y) → Prop) (w : ℕ → Debate N Y) :=
  P (transmit B.init (nextTurn B) (resultAt B) w)

theorem board_forward (B : Board X Z N) (P : (ℕ → Z × Y) → Prop) (h : boardWin B P) :
    Reactive (projected B P) := by
  obtain ⟨M,F,ok⟩ := h
  let endAt := fun u : X × M => fun b : TurnPlan N =>
    playTurn (B.tree u.1) (F.plan u.2 u.1) b
  let step := fun u : X × M => fun b =>
    (B.step u.1 (endAt u b),F.step u.2 u.1 (endAt u b))
  let out := fun u : X × M => fun b =>
    (F.plan u.2 u.1,F.extra u.2 u.1 (endAt u b))
  refine ⟨fun l => out (storeInput (B.init,F.init) step l),fun a => ?_⟩
  simp only [answer,history_scan]
  let u := wordScan (B.init,F.init) step a
  let w := fun i => (a i,out (u i) (a i))
  have eq : ∀ i, wordScan B.init (nextTurn B) w i = (u i).1 := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [wordScan,ih]; rfl
  change projected B P w
  unfold projected transmit
  simp only [eq]
  exact ok (fun i => (u i).1) (fun i => (u i).2) (fun i => endAt (u i) (a i))
    rfl rfl (fun _ => rfl) (fun _ => rfl) (fun i => ⟨a i,rfl⟩)

-- A response seeing an entire opposing plan can be replaced by one
-- local plan whose every possible result occurred among those responses.
def offeredResult (B : Board X Z N) (out : M → TurnPlan N → TurnPlan N × Y)
    (m : M) (x : X) (b : TurnPlan N) := playTurn (B.tree x) (out m b).1 b

theorem plan_exists (B : Board X Z N) (out : M → TurnPlan N → TurnPlan N × Y) (m : M) (x : X) :
    ∃ a : TurnPlan N, ∀ b, ∃ c, playTurn (B.tree x) a b = offeredResult B out m x c := by
  have eq := turn_minimax (B.tree x) (fun z => ∃ c, z = offeredResult B out m x c) (B.size x)
  exact eq.1.mp (eq.2.mpr (fun b => ⟨(out m b).1,b,rfl⟩))

variable [DecidableEq Z]

def localPlan (B : Board X Z N) (out : M → TurnPlan N → TurnPlan N × Y) (m : M) (x : X) :=
  (selectFinite (plan_exists B out m x)).val

def replayPlan (B : Board X Z N) (out : M → TurnPlan N → TurnPlan N × Y) (m : M) (x : X) (z : Z) :=
  if h : ∃ c, z = offeredResult B out m x c then (selectFinite h).val else fun _ => false

def internalize (B : Board X Z N) (m₀ : M) (step : M → TurnPlan N → M)
    (out : M → TurnPlan N → TurnPlan N × Y) : Tactics X Z Y M N :=
  ⟨m₀,localPlan B out,fun m x z => (out m (replayPlan B out m x z)).2,
    fun m x z => step m (replayPlan B out m x z)⟩

theorem internalize_correct (B : Board X Z N) (P : (ℕ → Z × Y) → Prop)
    (m₀ : M) (step : M → TurnPlan N → M) (out : M → TurnPlan N → TurnPlan N × Y)
    (win : ∀ a, projected B P (fun i => (a i,transmit m₀ step out a i))) :
    implementsPlay B (internalize B m₀ step out) P := by
  intro x m z start init sx sm legal
  let a := fun i => replayPlan B out (m i) (x i) (z i)
  have endEq : ∀ i, z i = offeredResult B out (m i) (x i) (a i) := by
    intro i
    obtain ⟨b,e⟩ := legal i
    have h : ∃ c, z i = offeredResult B out (m i) (x i) c :=
      e.symm ▸ (selectFinite (plan_exists B out (m i) (x i))).property b
    unfold a replayPlan
    rw [dite_eq_left h]
    exact (selectFinite h).property
  let w := fun i => (a i,transmit m₀ step out a i)
  have mem : ∀ i, wordScan m₀ step a i = m i := by
    intro i
    induction i with
    | zero => exact init.symm
    | succ i ih => rw [wordScan,ih]; exact (sm i).symm
  have leaf : ∀ i, resultAt B (x i) (w i) = (z i,(out (m i) (a i)).2) := by
    intro i
    simp only [w,transmit,mem]
    exact Prod.ext (endEq i).symm rfl
  have state : ∀ i, wordScan B.init (nextTurn B) w i = x i := by
    intro i
    induction i with
    | zero => exact start.symm
    | succ i ih => rw [wordScan,ih,nextTurn,leaf]; exact (sx i).symm
  have h : projected B P w := win a
  unfold projected transmit at h
  simp only [state,leaf] at h
  exact h

theorem board_iff (B : Board X Z N) (P : (ℕ → Z × Y) → Prop) :
    boardWin B P ↔ Reactive (projected B P) := by
  refine ⟨board_forward B P,?_⟩
  rintro ⟨f,h⟩
  refine ⟨_,_,internalize_correct B P [] (fun l b => b::l) f ?_⟩
  intro a
  have e : ∀ i, wordScan [] (fun l b => b::l) a i = past a i := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [wordScan,ih,past]
  simp only [transmit,e]
  exact h a

end Parity
