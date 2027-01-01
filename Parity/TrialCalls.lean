module
public import Parity.TrialProgram

@[expose] public section
namespace Parity
set_option maxHeartbeats 1600000
variable {Q : Type} {k : ℕ} {P : Program Q k} {x y : Fin k} {a : Bool} {u v t : ℕ}
    {f : ℕ → ℕ → Bool}

theorem trial_end (h : TestsPairs P x y f) (tr : trialAt P x y a u v t) :
    ∃ m ≥ t, ∃ q, visits (trialProgram P x y a) m (some q,argPair x y u v) ∧
      instruction (trialProgram P x y a) (some q,argPair x y u v) =
      (if f u v = a then some (some P.start,shiftReg y 1)
       else if a then some (none,0) else none) ∧ quiet (trialProgram P x y a) t (m+1) := by
  obtain ⟨m,l,q,w,e,b,s⟩ := trial_run x y a (h.2 u v) tr
  refine ⟨m,l,q,w,?_,s⟩
  simp only [instruction,trialProgram,trialControl,b]
  simp only [instruction] at e
  rw [e]

theorem trial_again (h : TestsPairs P x y f) (tr : trialAt P x y a u v t) (ans : f u v = a) :
    ∃ m > t, trialAt P x y a u (v+1) m ∧ quiet (trialProgram P x y a) t m := by
  obtain ⟨m,l,q,w,e,s⟩ := trial_end h tr
  simp only [ans,↓reduceIte] at e
  refine ⟨m+1,by omega,?_,s⟩
  have eq : (fun r => beforeBlock (some q,argPair x y u v) (shiftReg y 1) r -
      if shiftReg y 1 r = 2 then 1 else 0) = argPair x y u (v+1) := by
    funext r
    by_cases er : r = y
    · subst r; simp [argPair,beforeBlock,shiftReg,Ne.symm h.1]
    simp [argPair,beforeBlock,shiftReg,er]
  have go := next_visit w e
  rw [eq] at go
  exact go

theorem trial_clear (ne : x ≠ y)
    (tr : visits (trialProgram P x y true) t (none,argPair x y u v)) :
    ∃ m > t, trialAt P x y true (u+1) 0 m := by
  induction v generalizing t with
  | zero =>
    have go : instruction (trialProgram P x y true) (none,argPair x y u 0) =
        some (some P.start,shiftReg x 1) := by
      simp [instruction,trialProgram,trialControl,argPair,Ne.symm ne]
    have eq : (fun r => beforeBlock ((none : Option Q),argPair x y u 0) (shiftReg x 1) r -
        if shiftReg x 1 r = 2 then 1 else 0) = argPair x y (u+1) 0 := by
      funext r
      by_cases er : r = x
      · subst r; simp [argPair,beforeBlock,shiftReg]
      simp [argPair,beforeBlock,shiftReg,er]
    have w := next_visit tr go
    rw [eq] at w
    exact ⟨_,Nat.lt_succ_self _,w⟩
  | succ v ih =>
    have go : instruction (trialProgram P x y true) (none,argPair x y u (v+1)) =
        some (none,shiftReg y 2) := by
      simp [instruction,trialProgram,trialControl,argPair,Ne.symm ne]
    have eq : (fun r => beforeBlock ((none : Option Q),argPair x y u (v+1)) (shiftReg y 2) r -
        if shiftReg y 2 r = 2 then 1 else 0) = argPair x y u v := by
      funext r
      by_cases er : r = y
      · subst r; simp [argPair,beforeBlock,shiftReg,Ne.symm ne]
      simp [argPair,beforeBlock,shiftReg,er]
    have w := next_visit tr go
    rw [eq] at w
    obtain ⟨m,l,z⟩ := ih w
    exact ⟨m,by omega,z⟩

theorem trial_event (h : TestsPairs P x y f) (tr : trialAt P x y true u v t)
    (ans : f u v = false) :
    ∃ i > t, EventAt (trialProgram P x y true) i ∧ ∃ m > i, trialAt P x y true (u+1) 0 m := by
  obtain ⟨m,l,q,w,e,_⟩ := trial_end h tr
  simp only [ans,Bool.false_eq_true,↓reduceIte] at e
  have go := next_visit w e
  have eq : (fun r => beforeBlock (some q,argPair x y u v) 0 r -
      if (0 : Fin k → Fin 3) r = 2 then 1 else 0) = argPair x y u v := by
    funext r
    simp [beforeBlock]
  rw [eq] at go
  exact ⟨m+1,by omega,⟨go.1,by rw [go.2]; rfl⟩,trial_clear h.1 go⟩

end Parity
