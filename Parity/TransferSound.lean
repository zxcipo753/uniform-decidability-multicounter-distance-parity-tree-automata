module
public import Parity.TransferMachine

@[expose] public section
namespace Parity
set_option maxHeartbeats 2000000

variable {X T Y : Type} {D : ℕ}
def graphPaid (G : TransferGraph X T Y) (n : ℕ) (p : X) (x : ℕ) :=
  ∃ l, ArcWord G p l ∧ Process n l x

def header (w : ℕ → Bool) (x : ℕ) := (∀ i < x, w i = false) ∧ w x = true

def parsedInput (G : TransferGraph X T Y) (D : ℕ) (test : ℕ → Bool) (w : ℕ → Bool) (n : ℕ) :=
  ∃ x, header w x ∧ 0 < x ∧ test (x%D) = true ∧ graphPaid G n G.entry x

def certifies (G : TransferGraph X T Y) (test : ℕ → Bool) (w : ℕ → Bool) (n i : ℕ)
    (s : Option (TransferNode D X T Y)) (v : Values 4) : Prop :=
  match s with
  | none => True
  | some (.inl (b,r)) =>
    b = decide (0 < i) → r.val = i%D → (∀ j < i, w j = false) → v = pairValues i 0 →
      parsedInput G D test w n
  | some (.inr (.inl p)) => ∀ x, v = pairValues x 0 → graphPaid G n p x
  | some (.inr (.inr (.inl (p,a)))) => ∀ x t, v = pairValues (x+t) t →
      permitArc G p a = true → graphPaid G n p x
  | some (.inr (.inr (.inr (.inl (p,a,y))))) =>
    ∀ x t j, v = pairValues (scanUnary (G.machine p a) j).2 (t+j) →
      y = (scanUnary (G.machine p a) j).1 → x+t = n → G.enabled p a = true →
        graphPaid G n p x
  | some (.inr (.inr (.inr (.inr _)))) => False

variable (G : TransferGraph X T Y) (pos : 0 < D) (test : ℕ → Bool) (w : ℕ → Bool) (n : ℕ)

theorem transfer_invariant {i s v}
    (h : Arrives (transferMachine G pos test) w n i s v) : certifies G test w n i s v := by
  induction h with
  | done => trivial
  | @step i q v y o pay _ ih =>
    change execute pairSigns n v _ = _ at pay
    rcases q with (⟨b,r⟩|p|⟨p,a⟩|⟨p,a,z⟩|_)
    · intro seen res prior eq
      subst v
      cases h : w i with
      | false =>
        simp only [transferMachine,h,Bool.false_eq_true,↓reduceIte,up_a] at ih pay
        obtain rfl := Option.some.inj pay
        refine ih (by simp) ?_ ?_ rfl
        · simp only [res,Nat.mod_add_mod]
        intro j l
        by_cases a : j = i
        · exact a ▸ h
        exact prior _ (by omega)
      | true =>
        simp only [transferMachine,h,↓reduceIte,execute] at ih pay
        obtain rfl := Option.some.inj pay
        split at ih
        · rename_i good
          simp only [seen,res,Bool.and_eq_true,decide_eq_true_eq] at good
          exact ⟨i,⟨prior,h⟩,good.1,good.2,ih i rfl⟩
        exact False.elim ih
    · intro x eq
      subst v
      by_cases h : permitArc G p o.2 = true
      · simp only [transferMachine,ite_eq_left h,execute] at pay ih
        obtain rfl := Option.some.inj pay
        exact ih x 0 rfl h
      simp only [transferMachine,ite_eq_right h] at ih
      exact False.elim ih
    · intro x t eq legal
      subst v
      cases h : o.1 with
      | true =>
        simp only [transferMachine,h,↓reduceIte,both_up] at pay ih
        obtain rfl := Option.some.inj pay
        exact ih x (t+1) (by rw [Nat.add_assoc]) legal
      | false =>
        cases a with
        | none =>
          simp only [transferMachine,h,Bool.false_eq_true,↓reduceIte,terminal_list] at pay
          split at pay
          · rename_i sums
            exact ⟨[],.done legal,(last_transfer ..).mpr ⟨by omega,by omega⟩⟩
          contradiction
        | some a =>
          simp only [transferMachine,h,Bool.false_eq_true,↓reduceIte,finish_a] at pay ih
          split at pay
          · rename_i e
            obtain rfl := Option.some.inj pay
            exact ih x t 0 rfl rfl e legal
          contradiction
    · intro x t j eq state first legal
      subst v z
      cases h : o.1 with
      | true =>
        simp only [transferMachine,h,↓reduceIte,push_up] at pay ih
        obtain rfl := Option.some.inj pay
        exact ih x t (j+1) (by rw [Nat.add_assoc]; rfl) rfl first legal
      | false =>
        simp only [transferMachine,h,Bool.false_eq_true,↓reduceIte] at pay ih
        cases f : (G.machine p a).last (scanUnary (G.machine p a) j).1 with
        | none =>
          rw [f] at ih
          exact False.elim ih
        | some z =>
          rw [f] at pay ih
          simp only [push_end] at pay
          split at pay
          · rename_i last
            obtain rfl := Option.some.inj pay
            obtain ⟨l,path,rest⟩ := ih _ rfl
            exact ⟨_,.cons legal path,_,⟨t,j,⟨by omega,by omega⟩,by simp [outputOf,f],
              by omega,by omega⟩,rest⟩
          contradiction
    · exact ih

theorem transfer_sound (path : Arrives (transferMachine G pos test) w n 0
    (some (transferMachine G pos test).start) 0) : parsedInput G D test w n := by
  exact transfer_invariant G pos test w n path rfl (by simp) (by simp) (by
    funext i; simp [pairValues])

end Parity
