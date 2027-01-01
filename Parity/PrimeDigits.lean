module
public import Parity.UnaryRatio
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
namespace Parity

def oddBase : ℕ → ℕ
  | 0 => 3
  | j+1 => Nat.find (Nat.exists_infinite_primes (oddBase j + 1))

theorem base_prime (i : ℕ) : (oddBase i).Prime := by
  cases i with
  | zero => exact Nat.prime_three
  | succ j => exact (Nat.find_spec (Nat.exists_infinite_primes (oddBase j + 1))).2

theorem base_inc : StrictMono oddBase :=
  strictMono_nat_of_lt_succ fun i =>
    (Nat.find_spec (Nat.exists_infinite_primes (oddBase i + 1))).1

theorem base_large (i : ℕ) : 2 < oddBase i :=
  lt_of_lt_of_le (by decide : 2 < oddBase 0) (base_inc.monotone (Nat.zero_le i))

variable {k : ℕ}

def digitP (i : Fin k) := oddBase i.val
def regCode (v : Fin k → ℕ) := ∏ i, digitP i ^ v i
def regDivisor (k : ℕ) := 2 * ∏ i : Fin k, digitP i

theorem no_product_prime {p : ℕ} (hp : p.Prime) (s : Finset (Fin k)) (f : Fin k → ℕ)
    (h : ∀ i ∈ s, ¬p ∣ f i) : ¬p ∣ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simpa using hp.not_dvd_one
  | @insert i s ni ih =>
    rw [Finset.prod_insert ni,hp.dvd_mul]
    exact not_or_intro (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

theorem no_power_prime {p x : ℕ} (hp : p.Prime) (h : ¬p ∣ x) (n : ℕ) :
    ¬p ∣ x^n := by
  induction n with
  | zero => simpa using hp.not_dvd_one
  | succ n ih => rw [pow_succ,hp.dvd_mul]; exact not_or_intro ih h

theorem reg_odd (v : Fin k → ℕ) : ¬ 2 ∣ regCode v := by
  apply no_product_prime Nat.prime_two
  intro i _
  exact no_power_prime Nat.prime_two
    (fun h => (base_large i.val).ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two
      (base_prime i.val)).mp h)) _

theorem divisor_positive (k : ℕ) : 0 < regDivisor k := by
  have h : ¬ 2 ∣ ∏ i : Fin k, digitP i := by
    apply no_product_prime Nat.prime_two
    intro i _
    exact fun d => (base_large i.val).ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two
      (base_prime i.val)).mp d)
  exact Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (fun e => h (e.symm ▸ dvd_zero 2)))

theorem digit_zero (v : Fin k → ℕ) (i : Fin k) :
    ¬ digitP i ∣ regCode v ↔ v i = 0 := by
  have hp : (digitP i).Prime := base_prime _
  constructor
  · intro h
    by_contra ne
    obtain ⟨a,eq⟩ := Nat.exists_eq_succ_of_ne_zero ne
    have d : digitP i ^ v i ∣ regCode v :=
      Finset.dvd_prod_of_mem (fun j => digitP j ^ v j) (Finset.mem_univ i)
    rw [eq,pow_succ] at d
    exact h (dvd_trans (dvd_mul_left _ _) d)
  intro e
  apply no_product_prime hp
  intro j _
  by_cases same : i = j
  · subst j
    rw [e,pow_zero]
    exact hp.not_dvd_one
  apply no_power_prime hp
  exact fun d => same (Fin.ext (base_inc.injective
    ((Nat.prime_dvd_prime_iff_eq hp (base_prime j.val)).mp d)))

def unrelated (k x : ℕ) := ∀ i : Fin k, ¬ digitP i ∣ x

instance (k x : ℕ) : Decidable (unrelated k x) := by
  unfold unrelated
  infer_instance

theorem power_unrelated (k j : ℕ) : unrelated k (2^j) :=
  fun i => no_power_prime (base_prime i.val) (fun d =>
    (base_large i.val).ne ((Nat.prime_dvd_prime_iff_eq (base_prime i.val) Nat.prime_two).mp d).symm) j

def readZeros (k x : ℕ) := fun i : Fin k => decide (¬ digitP i ∣ x)

theorem read_zeros {c : ℕ} (h : unrelated k c) (v : Fin k → ℕ) :
    readZeros k ((c * regCode v) % regDivisor k) = fun i => decide (v i = 0) := by
  funext i
  have d : digitP i ∣ regDivisor k :=
    dvd_trans (Finset.dvd_prod_of_mem digitP (Finset.mem_univ i)) (dvd_mul_left _ _)
  have hp : (digitP i).Prime := base_prime _
  simp only [readZeros,Nat.dvd_mod_iff d,hp.dvd_mul,h i,false_or,digit_zero]

theorem code_zero : regCode (fun _ : Fin k => 0) = 1 := by simp [regCode]

end Parity
