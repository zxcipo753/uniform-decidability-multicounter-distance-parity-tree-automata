module
public import Parity.PrimeDigits

@[expose] public section
namespace Parity
set_option maxHeartbeats 1200000
variable {k : ℕ} {Q : Type} {c : ℕ}

def advanceNumber (a : Fin 3) (x : ℕ) :=
  x + (if a = 1 then 1 else 0) - (if a = 2 then 1 else 0)

def digitStep (v : Fin k → ℕ) (u : Fin k → Fin 3) :=
  fun i => advanceNumber (u i) (v i)

def factorCode (u : Fin k → Fin 3) :=
  ∏ i, digitP i ^ (if u i = 1 then 2 else if u i = 2 then 0 else 1 : ℕ)

theorem code_advance (v : Fin k → ℕ) (u : Fin k → Fin 3) (ok : ∀ i, u i = 2 → v i ≠ 0) :
    regCode (digitStep v u) * (∏ i : Fin k, digitP i) = regCode v * factorCode u := by
  unfold regCode factorCode
  rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← pow_succ,← pow_add]
  congr 1
  specialize ok i
  unfold digitStep advanceNumber
  split_ifs <;> omega

def eventFactor (b : Bool) := if b then 2 else 1

def encodeMove (b : Bool) (z : Fin k → Bool) (u : Fin k → Fin 3) :=
  ratio (divisor_positive k) ((if b then 1 else 2) * factorCode u)
    (fun x => decide (readZeros k x = z ∧ eventFactor b ∣ x))

theorem factor_read (b : Bool) (v : Fin k → ℕ) (c : ℕ) :
    eventFactor b ∣ (c * regCode v) % regDivisor k ↔ eventFactor b ∣ c := by
  cases b
  · simp [eventFactor]
  have d : 2 ∣ regDivisor k := dvd_mul_right _ _
  simp only [eventFactor,↓reduceIte,Nat.dvd_mod_iff d,Nat.prime_two.dvd_mul,reg_odd,or_false]

theorem encoded_move (v : Fin k → ℕ) (b : Bool) (z : Fin k → Bool) (u : Fin k → Fin 3)
    (ok : ∀ i, u i = 2 → z i = false) (cop : unrelated k c) (y : ℕ) :
    outputOf (encodeMove b z u) (c * regCode v) = some y ↔
      (fun i => decide (v i = 0)) = z ∧
      ∃ a, c = eventFactor b * a ∧ y = a * regCode (digitStep v u) := by
  rw [encodeMove,ratio_output,decide_eq_true_eq,read_zeros cop,factor_read]
  have key (e : (fun i => decide (v i = 0)) = z) (a : ℕ) (ha : c = eventFactor b * a) :
      a * regCode (digitStep v u) * regDivisor k =
        c * regCode v * ((if b then 1 else 2) * factorCode u) := by
    have safe : ∀ i, u i = 2 → v i ≠ 0 := by
      intro i h
      have := ok i h
      rw [← e] at this
      simpa using this
    unfold regDivisor
    calc
      _ = (2*a) * (regCode (digitStep v u) * (∏ i : Fin k, digitP i)) := by ac_rfl
      _ = _ := by
        rw [code_advance v u safe,ha]
        cases b <;> simp [eventFactor] <;> ac_rfl
  constructor
  · rintro ⟨⟨e,a,h⟩,eq⟩
    exact ⟨e,a,h,Nat.mul_right_cancel (divisor_positive k) (eq.trans (key e a h).symm)⟩
  rintro ⟨e,a,h,rfl⟩
  exact ⟨⟨e,a,h⟩,key e a h⟩

theorem advance_code (P : Program Q k) (r : Record Q k) (z : Fin k → Bool) (q : Q)
    (u : Fin k → Fin 3) (ok : P.next r.1 z = some (q,u)) (cop : unrelated k c)
    (y : ℕ) :
    outputOf (encodeMove (P.event r.1) z u) (c * regCode r.2) = some y →
      instruction P r = some (q,u) ∧ (advanceRecord P r).1 = q ∧
      ∃ a, c = eventFactor (P.event r.1) * a ∧ unrelated k a ∧
        y = a * regCode (advanceRecord P r).2 := by
  intro h
  obtain ⟨e,a,ha,hy⟩ := (encoded_move r.2 _ _ _ (P.safe _ _ _ _ ok) cop y).mp h
  have ins : instruction P r = some (q,u) := by unfold instruction; rw [e,ok]
  rw [advanceRecord,ins]
  exact ⟨rfl,rfl,a,ha,fun i d => cop i (ha.symm ▸ dvd_mul_of_dvd_right d _),hy⟩

end Parity
