module
public import Parity.ChargeList

@[expose] public section
namespace Parity
variable {k n K : ℕ}

def clearsAt (l : List (Command k)) := finishChargeBits (fun _ => false) l
def addedAt (l : List (Command k)) := finishValues 0 l

theorem effect_list (v : Values k) (b : ChargeBits k) (l : List (Command k)) (i : Fin k) :
    finishValues v l i = (if clearsAt l i then 0 else v i) + addedAt l i ∧
    finishChargeBits b l i = (clearsAt l i || b i) ∧ addedAt l i ≤ l.length := by
  induction l generalizing v b with
  | nil => simp [finishValues,finishChargeBits,clearsAt,addedAt]
  | cons c l ih =>
    cases c with
    | inr j =>
      have w := ih v b
      exact ⟨w.1,w.2.1,Nat.le_succ_of_le w.2.2⟩
    | inl a =>
      have w := ih (act a v) (rearm a b)
      have z := ih (act a 0) (rearm a (fun _ => false))
      change finishValues (act a v) l i =
        (if finishChargeBits (rearm a (fun _ => false)) l i then 0 else v i) +
          finishValues (act a 0) l i ∧
        finishChargeBits (rearm a b) l i =
          (finishChargeBits (rearm a (fun _ => false)) l i || b i) ∧
        finishValues (act a 0) l i ≤ l.length + 1
      rw [w.1,w.2.1,z.2.1,z.1]
      have := w.2.2
      cases a with
      | idle => cases clearsAt l i <;> simp [act,rearm] <;> omega
      | reset j =>
        by_cases e : i = j
        · subst j
          cases clearsAt l i <;> simp [act,rearm] <;> omega
        cases clearsAt l i <;> simp [act,rearm,e] <;> omega
      | add j =>
        by_cases e : i = j
        · subst j
          cases clearsAt l i <;> simp [act,rearm] <;> omega
        cases clearsAt l i <;> simp [act,rearm,e] <;> omega

def keepCharge (b f : ChargeBits k) (l : List (Command k)) : ChargeBits k :=
  fun i => finishChargeBits b l i && f i

def chargeCode (b f : ChargeBits k) (l : List (Command k)) (i : Fin k) : Fin 3 :=
  if keepCharge b f l i = true ∧ clearsAt l i = false then
    if addedAt l i = 0 then 0 else 1
  else 2

def belowTrue (n : ℕ) (v : Values k) : ChargeBits k := fun i => decide (v i ≤ n)

theorem charge_forward (v w : Values k) (b : ChargeBits k) (l : List (Command k))
    (h : ∀ i, v i ≤ n → b i = true) (low : ∀ i, w i ≤ v i) :
    let f := belowTrue n (finishValues v l)
    let y := vector (chargeCode b f l) w
    (∀ i, finishValues v l i ≤ n → keepCharge b f l i = true) ∧
    (∀ i, y i ≤ finishValues v l i) ∧ (∀ i, y i ≤ n) := by
  intro f y
  refine ⟨fun i le => ?_,?_⟩
  · simp [keepCharge,f,belowTrue,le,(report_forward true v b l h).2 i le]
  suffices both : ∀ i, y i ≤ finishValues v l i ∧ y i ≤ n from
    ⟨fun i => (both i).1,fun i => (both i).2⟩
  intro i
  have := low i
  simp only [y,vector,chargeCode]
  split
  · rename_i e
    have a := e.1
    simp only [keepCharge,f,belowTrue,Bool.and_eq_true,decide_eq_true_eq] at a
    have ok := a.2
    have eq := (effect_list v b l i).1
    rw [e.2] at eq
    simp only [Bool.false_eq_true,↓reduceIte] at eq
    split <;> simp [updateCounter] <;> omega
  simp [updateCounter]

theorem charge_backward (v w : Values k) (b f : ChargeBits k) (l : List (Command k))
    (len : l.length ≤ K)
    (h : ∀ i, b i = true → v i ≤ w i * K + K) :
    ∀ i, keepCharge b f l i = true →
      finishValues v l i ≤ vector (chargeCode b f l) w i * K + K := by
  intro i on
  obtain ⟨ev,eb,bd⟩ := effect_list v b l i
  simp only [vector,chargeCode,on,true_and]
  simp only [keepCharge,Bool.and_eq_true] at on
  have active := on.1
  rw [eb] at active
  cases e : clearsAt l i with
  | true =>
    rw [e] at ev
    simp [updateCounter,ev]; omega
  | false =>
    rw [e] at ev active
    have := h i (by simpa using active)
    simp only [Bool.false_eq_true,↓reduceIte] at ev
    simp only [↓reduceIte]
    split <;> simp [updateCounter,Nat.add_mul] <;> omega

end Parity
