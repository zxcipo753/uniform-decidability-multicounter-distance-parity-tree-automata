module
public import Parity.TraceTests
public import Parity.Serial

@[expose] public section
namespace Parity
set_option maxHeartbeats 1400000
variable {Q : Type} {k : ℕ}

-- A predicate subroutine returns its answer in the final control
-- location. Its two inputs must survive the call and workspace is clean.
inductive Answers (P : Program Q k) (v : Values k) (b : Bool) : Record Q k → Prop
  | done (q) (e : instruction P (q,v) = none) (ans : P.event q = b) :
      Answers P v b (q,v)
  | step (c) (e : instruction P c ≠ none) (next : Answers P v b (advanceRecord P c)) :
      Answers P v b c

def argPair (x y : Fin k) (u v : ℕ) : Values k :=
  fun r => if r = x then u else if r = y then v else 0

def TestsPairs (P : Program Q k) (x y : Fin k) (f : ℕ → ℕ → Bool) :=
  x ≠ y ∧ ∀ u v, Answers P (argPair x y u v) (f u v) (P.start,argPair x y u v)

def shiftReg (r : Fin k) (d : Fin 3) (j : Fin k) := if j = r then d else 0

def trialControl (P : Program Q k) (x y : Fin k) (a : Bool) :
    Option Q → (Fin k → Bool) → Option (Option Q × (Fin k → Fin 3))
  | none,z => if z y then some (some P.start,shiftReg x 1) else some (none,shiftReg y 2)
  | some q,z =>
    match P.next q z with
    | some (q',op) => some (some q',op)
    | none =>
      if P.event q = a then some (some P.start,shiftReg y 1)
      else if a then some (none,0) else none

def trialProgram (P : Program Q k) (x y : Fin k) (a : Bool) : Program (Option Q) k :=
  ⟨some P.start,Option.isNone,trialControl P x y a,by
    intro q z q' op eq j h
    cases q with
    | none =>
      simp only [trialControl] at eq
      split at eq <;> cases eq
      · unfold shiftReg at h; split at h <;> contradiction
      · by_cases e : j = y
        · subst j; simp_all
        · simp [shiftReg,e] at h
    | some q =>
      simp only [trialControl] at eq
      split at eq
      · rename_i p u e
        cases eq
        exact P.safe _ _ _ _ e j h
      split_ifs at eq <;> cases eq
      · unfold shiftReg at h; split at h <;> contradiction
      · change (0 : Fin 3) = 2 at h; contradiction⟩

def visits (P : Program Q k) (t : ℕ) (c : Record Q k) :=
  Live P t ∧ computation P t = c

def quiet (P : Program Q k) (s t : ℕ) :=
  ∀ i, s ≤ i → i < t → P.event (computation P i).1 = false

variable {P : Program Q k} {t : ℕ} {c : Record Q k}

theorem next_visit (e : visits P t c) {q : Q} {op : Fin k → Fin 3}
    (go : instruction P c = some (q,op)) :
    visits P (t+1) (q,fun j => beforeBlock c op j - if op j = 2 then 1 else 0) := by
  constructor
  · intro i l
    rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl|lt
    · rw [e.2,go]; simp
    exact e.1 _ lt
  rw [computation,e.2,advanceRecord,go]

variable (x y : Fin k) (a : Bool)

def trialAt (P : Program Q k) (x y : Fin k) (a : Bool) (u v t : ℕ) :=
  visits (trialProgram P x y a) t (some P.start,argPair x y u v)

theorem trial_start (P : Program Q k) : trialAt P x y a 0 0 0 := by
  have eq : argPair x y 0 0 = 0 := by funext r; simp [argPair]
  exact ⟨fun _ h => (Nat.not_lt_zero _ h).elim,by rw [eq]; rfl⟩

theorem trial_run {v : Values k} {b : Bool} (h : Answers P v b c)
    (here : visits (trialProgram P x y a) t (some c.1,c.2)) :
    ∃ m ≥ t, ∃ q, visits (trialProgram P x y a) m (some q,v) ∧
      instruction P (q,v) = none ∧ P.event q = b ∧ quiet (trialProgram P x y a) t (m+1) := by
  induction h generalizing t with
  | done q e ans =>
    refine ⟨t,le_rfl,q,here,e,ans,fun i l r => ?_⟩
    rw [show i = t by omega,here.2]; rfl
  | step c e _ ih =>
    obtain ⟨⟨q,op⟩,go⟩ := Option.ne_none_iff_exists'.mp e
    have eq : instruction (trialProgram P x y a) (some c.1,c.2) = some (some q,op) := by
      simp only [instruction,trialProgram,trialControl]
      unfold instruction at go
      rw [go]
    have nxt : visits (trialProgram P x y a) (t+1)
        (some (advanceRecord P c).1,(advanceRecord P c).2) := by
      rw [advanceRecord,go]
      exact next_visit here eq
    obtain ⟨m,l,p,f,g,u,w⟩ := ih nxt
    refine ⟨m,by omega,p,f,g,u,fun i le lt => ?_⟩
    rcases le.eq_or_lt with rfl|hi
    · rw [here.2]; rfl
    exact w _ hi lt

end Parity
