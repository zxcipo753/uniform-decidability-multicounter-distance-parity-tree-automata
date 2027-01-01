module
public import Parity.CodeUpdate

@[expose] public section
namespace Parity

abbrev UWord (k : ℕ) := List (Unary (Fin (regDivisor k)))
variable {k n x y c : ℕ}

def divideDigit (i : Fin k) :=
  ratio (divisor_positive k) (regDivisor k / digitP i) (fun _ => true)

theorem divide_digit (i : Fin k) (x y : ℕ) :
    outputOf (divideDigit i) x = some y ↔ x = digitP i * y := by
  have d : digitP i ∣ regDivisor k :=
    dvd_trans (Finset.dvd_prod_of_mem digitP (Finset.mem_univ i)) (dvd_mul_left _ _)
  have eq := Nat.div_mul_cancel d
  have pos : 0 < regDivisor k / digitP i := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h,Nat.zero_mul] at eq
    exact (divisor_positive k).ne eq
  rw [divideDigit,ratio_output]
  simp only [true_and]
  have a : y * regDivisor k = digitP i * y * (regDivisor k / digitP i) := by
    calc
      _ = y * (regDivisor k / digitP i * digitP i) := by rw [eq]
      _ = _ := by ac_rfl
  rw [a]
  exact ⟨fun h => (Nat.mul_right_cancel pos h).symm,fun h => by rw [h]⟩

def clearing (l : UWord k) := ∀ a ∈ l, ∃ i : Fin k, a = divideDigit i

theorem residual_persists (l : UWord k) (cl : clearing l) (cop : unrelated k c)
    (p : Process n l (c*x)) : c = 1 := by
  induction l generalizing x with
  | nil => exact (residual_one ((last_transfer ..).mp p).2).1
  | cons a l ih =>
    obtain ⟨i,rfl⟩ := cl a (by simp)
    obtain ⟨y,t,next⟩ := p
    have h := (divide_digit i _ _).mp ((transfer_iff ..).mp t).2
    have hp : (digitP i).Prime := base_prime _
    have d := (hp.dvd_mul.mp (show digitP i ∣ c*x from ⟨y,h⟩)).resolve_left (cop i)
    obtain ⟨z,rfl⟩ := d
    have hy : y = c*z := by
      apply Nat.mul_left_cancel hp.pos
      rw [← h]
      ac_rfl
    subst y
    exact ih (fun a m => cl a (by simp [m])) next

def clearable (k x : ℕ) := ∃ l : UWord k, clearing l ∧ ∃ n, Process n l x

theorem clear_step (i : Fin k) (h : clearable k x) : clearable k (digitP i * x) := by
  obtain ⟨l,cl,n,h'⟩ := h
  refine ⟨divideDigit i :: l,?_,max (digitP i * x) n,x,?_,process_mono l h' (le_max_right _ _)⟩
  · intro a mem
    rcases List.mem_cons.mp mem with rfl | m
    · exact ⟨i,rfl⟩
    exact cl a m
  exact (transfer_iff ..).mpr ⟨le_max_left _ _,(divide_digit i _ _).mpr rfl⟩

theorem clear_power (i : Fin k) (h : clearable k x) (a : ℕ) :
    clearable k (digitP i ^ a * x) := by
  induction a with
  | zero => simpa using h
  | succ a ih =>
    rw [pow_succ',Nat.mul_assoc]
    exact clear_step i ih

theorem clear_code (v : Fin k → ℕ) : clearable k (regCode v) := by
  suffices h : ∀ s : Finset (Fin k), clearable k (∏ i ∈ s, digitP i ^ v i) from h _
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact ⟨[],(fun _ m => by cases m),1,(last_transfer ..).mpr ⟨le_rfl,rfl⟩⟩
  | @insert i s ni ih =>
    rw [Finset.prod_insert ni]
    exact clear_power i ih _

end Parity
