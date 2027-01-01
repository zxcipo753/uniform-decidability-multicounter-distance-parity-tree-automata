module
public import Parity.Width

@[expose] public section
namespace Parity

variable {X A R : Type} {E : Arena X A R} {e : ℕ}

def Registered (E : Arena X A R) (e : ℕ) (reg : X → ℕ) :=
  ∀ x u v y, E.offer x u → E.dest x u v = some y →
    match resetMark E x u v with
    | some m => m = max (reg x) (E.priority x u v) ∧ m ≤ e ∧ reg y = 0
    | none => reg y = max (reg x) (E.priority x u v)

theorem register_peak {reg : X → ℕ} (h : Registered E e reg)
    (x : ℕ → X) (u : ℕ → A) (v : ℕ → R)
    (path : ∀ i, E.offer (x i) (u i) ∧ E.dest (x i) (u i) (v i) = some (x (i+1)))
    (hits : Often (fun i => resetMark E (x i) (u i) (v i) = some e)) :
    Peak (fun i => E.priority (x i) (u i) (v i)) e := by
  let p := fun i => E.priority (x i) (u i) (v i)
  let r := fun i => reg (x i)
  let m := fun i => resetMark E (x i) (u i) (v i)
  have step : ∀ i, (m i = none ∧ r (i+1) = max (r i) (p i)) ∨
      (m i = some (max (r i) (p i)) ∧ max (r i) (p i) ≤ e ∧ r (i+1) = 0) := by
    intro i
    have s := h _ _ _ _ (path i).1 (path i).2
    cases eq : resetMark E (x i) (u i) (v i) with
    | none => rw [eq] at s; exact Or.inl ⟨eq,s⟩
    | some j =>
      rw [eq] at s
      obtain ⟨rfl,le,z⟩ := s
      exact Or.inr ⟨eq,le,z⟩
  have bound : ∀ i, p i ≤ e := by
    intro i
    by_contra! lt
    have high : ∀ j ≥ i, m j = none ∧ e < r (j+1) := by
      intro j ij
      induction j,ij using Nat.le_induction with
      | base => rcases step i with ⟨a,b⟩|⟨_,a,_⟩ <;> first | exact ⟨a,by omega⟩ | omega
      | succ j _ ih =>
        rcases step (j+1) with ⟨a,b⟩|⟨_,a,_⟩ <;> first | exact ⟨a,by omega⟩ | omega
    obtain ⟨j,lo,hj⟩ := hits i
    cases ((high _ lo).1.symm.trans hj)
  refine ⟨⟨0,fun j _ => bound j⟩,fun i => ?_⟩
  by_cases zero : e = 0
  · exact ⟨i,le_rfl,by have z := bound i; change p i = e; omega⟩
  by_contra none
  have low : ∀ j ≥ i, p j < e := fun j l => (bound j).lt_of_ne (fun eq => none ⟨j,l,eq⟩)
  obtain ⟨a,ia,ma⟩ := hits i
  have z : r (a+1) = 0 := by
    rcases step a with ⟨eq,_⟩|⟨_,_,z⟩
    · cases (eq.symm.trans ma)
    · exact z
  have small : ∀ j ≥ a+1, r j < e := by
    intro j l
    induction j,l using Nat.le_induction with
    | base => omega
    | succ j g ih =>
      have := low j (by omega)
      rcases step j with ⟨_,b⟩|⟨_,_,b⟩ <;> omega
  obtain ⟨j,aj,mj⟩ := hits (a+1)
  rcases step j with ⟨eq,_⟩|⟨eq,_,_⟩
  · cases (eq.symm.trans mj)
  · have := Option.some.inj (eq.symm.trans mj)
    have := small j aj
    have := low j (by omega)
    omega

theorem register_even {reg : X → ℕ} (h : Registered E e reg) (even : e%2 = 0) : TopEven E e :=
  fun x u v path hits => ⟨e,even,register_peak h x u v path hits⟩

theorem register_odd {reg : X → ℕ} (h : Registered E e reg) (odd : e%2 = 1) : TopOdd E e := by
  rintro x u v path hits ⟨j,even,peak⟩
  have := peak_unique peak (register_peak h x u v path hits)
  omega

end Parity
