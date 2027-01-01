module
public import Parity.MixedCounters

@[expose] public section
namespace Parity
variable {k n K : ℕ}

abbrev ChargeBits (k : ℕ) := Fin k → Bool

def rearm (a : Action k) (b : ChargeBits k) : ChargeBits k :=
  match a with
  | .reset i => fun j => if j = i then true else b j
  | _ => b

def finishValues (v : Values k) : List (Command k) → Values k
  | [] => v
  | .inl a :: l => finishValues (act a v) l
  | .inr _ :: l => finishValues v l

def finishChargeBits (b : ChargeBits k) : List (Command k) → ChargeBits k
  | [] => b
  | .inl a :: l => finishChargeBits (rearm a b) l
  | .inr _ :: l => finishChargeBits b l

def flagReport (u : Bool) (b : ChargeBits k) : List (Command k) → Bool
  | [] => false
  | .inl a :: l => flagReport u (rearm a b) l
  | .inr i :: l => (b i == u) || flagReport u b l

def hitReport (u : Bool) (n : ℕ) (v : Values k) : List (Command k) → Bool
  | [] => false
  | .inl a :: l => hitReport u n (act a v) l
  | .inr i :: l => (decide (v i ≤ n) == u) || hitReport u n v l

theorem hit_exact (u : Bool) (n : ℕ) (v : Values k) (l : List (Command k)) :
    execute (fun _ => !u) n v l =
      if hitReport u n v l then none else some (finishValues v l) := by
  induction l generalizing v with
  | nil => rfl
  | cons a l ih =>
    cases a with
    | inl a => exact ih _
    | inr i =>
      rw [execute,ih,hitReport,finishValues]
      cases u <;> cases decide (v i ≤ n) <;> rfl

-- u = true rewards a witness. The other mode penalizes a violation.
def favors (u a b : Bool) := if u then a = true → b = true else b = true → a = true

theorem favors_or {u a b c d : Bool} (ab : favors u a b) (cd : favors u c d) :
    favors u (a || c) (b || d) := by
  cases u <;> simp only [favors,Bool.false_eq_true,↓reduceIte,Bool.or_eq_true] at *
    <;> exact Or.imp ab cd

theorem report_forward (u : Bool) (v : Values k) (b : ChargeBits k) (l : List (Command k))
    (h : ∀ i, v i ≤ n → b i = true) :
    favors u (hitReport u n v l) (flagReport u b l) ∧
    ∀ i, finishValues v l i ≤ n → finishChargeBits b l i = true := by
  induction l generalizing v b with
  | nil => exact ⟨by cases u <;> exact id,h⟩
  | cons a l ih =>
    cases a with
    | inl a =>
      refine ih _ _ ?_
      intro j le
      cases a <;> simp only [act,rearm] at *
      · exact h j le
      · split at le
        · rename_i eq
          subst j
          exact h _ (by omega)
        exact h j le
      · split
        · rfl
        split at le <;> first | contradiction | exact h j le
    | inr i =>
      obtain ⟨a,c⟩ := ih _ _ h
      refine ⟨favors_or ?_ a,c⟩
      specialize h i
      cases u <;> by_cases e : v i ≤ n <;> simp_all [favors]

theorem report_backward (u : Bool) (v : Values k) (b : ChargeBits k) (l : List (Command k))
    (room : l.length ≤ n) (h : ∀ i, b i = true → v i + l.length ≤ n) :
    favors u (flagReport u b l) (hitReport u n v l) := by
  induction l generalizing v b with
  | nil => cases u <;> exact id
  | cons a l ih =>
    simp only [List.length_cons] at h room
    cases a with
    | inl a =>
      refine ih _ _ (by omega) ?_
      intro i hi
      cases a with
      | idle => have := h i hi; change v i + _ ≤ _; omega
      | add j =>
        have := h i hi
        simp only [act]
        split <;> first | subst i; omega | omega
      | reset j =>
        simp only [rearm] at hi
        simp only [act]
        split
        · rename_i eq
          subst i
          omega
        · split at hi <;> first | contradiction | have := h i hi; omega
    | inr i =>
      refine favors_or ?_ (ih v b (by omega) (fun j e => by have := h j e; omega))
      specialize h i
      have a : b i = true → v i ≤ n := fun e => by have := h e; omega
      cases u <;> cases e : b i <;> by_cases lt : v i ≤ n <;> simp_all [favors]

end Parity
