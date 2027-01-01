module
public import Parity.TrialCalls

@[expose] public section
namespace Parity
set_option maxHeartbeats 1800000
variable {Q : Type} {k : ℕ} {P : Program Q k} {x y : Fin k} {a : Bool} {u v t : ℕ}
    {f : ℕ → ℕ → Bool}

theorem trial_prefix (h : TestsPairs P x y f) (tr : trialAt P x y a u 0 t)
    (answers : ∀ j < v, f u j = a) :
    ∃ m ≥ t + v, trialAt P x y a u v m ∧ quiet (trialProgram P x y a) t m := by
  induction v with
  | zero => exact ⟨t,le_rfl,tr,fun i l b => (Nat.not_lt_of_ge l b).elim⟩
  | succ v ih =>
    obtain ⟨w,l,s,e⟩ := ih (fun j jv => answers j (by omega))
    obtain ⟨m,b,s',e'⟩ := trial_again h s (answers v (Nat.lt_succ_self _))
    refine ⟨m,by omega,s',fun j u v => ?_⟩
    rcases lt_or_ge j w with p|p
    · exact e j u p
    exact e' j p v

theorem trial_forever (h : TestsPairs P x y f) (tr : trialAt P x y a u 0 t)
    (answers : ∀ j, f u j = a) (i : ℕ) :
    instruction (trialProgram P x y a) (computation (trialProgram P x y a) i) ≠ none ∧
    (t ≤ i → ¬EventAt (trialProgram P x y a) i) := by
  obtain ⟨m,l,s,e⟩ := trial_prefix (v := i+1) h tr (fun j _ => answers j)
  exact ⟨s.1 i (by omega),fun le ev =>
    Bool.false_ne_true ((e i le (by omega)).symm.trans ev.2)⟩

theorem next_candidate (h : TestsPairs P x y f) (tr : trialAt P x y true u 0 t)
    (bad : ¬ ∀ v, f u v = true) :
    ∃ i > t, EventAt (trialProgram P x y true) i ∧
       ∃ m > i, trialAt P x y true (u+1) 0 m := by
  push Not at bad
  have fail := Nat.find_spec bad
  have before : ∀ j < Nat.find bad, f u j = true :=
    fun _ l => by_contra (Nat.find_min bad l)
  obtain ⟨m,le,s,_⟩ := trial_prefix h tr before
  obtain ⟨i,b,e,v⟩ := trial_event h s (by simpa using fail)
  exact ⟨i,by omega,e,v⟩

theorem reach_candidate (h : TestsPairs P x y f) (u : ℕ)
    (bad : ∀ j < u, ¬∀ v, f j v = true) : ∃ t ≥ u, trialAt P x y true u 0 t := by
  induction u with
  | zero => exact ⟨0,le_rfl,trial_start ..⟩
  | succ u ih =>
    obtain ⟨t,l,s⟩ := ih (fun j b => bad j (by omega))
    obtain ⟨i,b,_,m,c,w⟩ := next_candidate h s (bad u (by omega))
    exact ⟨m,by omega,w⟩

theorem trial_finite (h : TestsPairs P x y f) :
    (∃ b, ∀ j, EventAt (trialProgram P x y true) j → j ≤ b) ↔ ∃ u, ∀ v, f u v = true := by
  classical
  constructor
  · rintro ⟨b,l⟩
    by_contra fail
    have e := not_exists.mp fail
    obtain ⟨t,s,tr⟩ := reach_candidate h b (fun j _ => e j)
    obtain ⟨i,big,ev,_⟩ := next_candidate h tr (e b)
    have := l i ev
    omega
  intro e
  obtain ⟨t,_,tr⟩ := reach_candidate h (Nat.find e) (fun _ l => Nat.find_min e l)
  refine ⟨t,fun i hi => ?_⟩
  exact le_of_not_gt fun gt => (trial_forever h tr (Nat.find_spec e) i).2 gt.le hi

theorem trial_halts (h : TestsPairs P x y f) :
    (∃ n, instruction (trialProgram P x y false) (computation (trialProgram P x y false) n) = none)
      ↔ ∃ v, f 0 v = true := by
  have tr := trial_start x y false P
  constructor
  · rintro ⟨n,halt⟩
    by_contra bad
    exact (trial_forever h tr (fun j => by simpa using not_exists.mp bad j) n).1 halt
  intro e
  have before : ∀ j < Nat.find e, f 0 j = false := by
    intro j l
    simpa using Nat.find_min e l
  obtain ⟨t,_,s,_⟩ := trial_prefix h tr before
  obtain ⟨m,_,q,w,op,_⟩ := trial_end h s
  exact ⟨m,by rw [w.2,op,Nat.find_spec e]; rfl⟩

end Parity
