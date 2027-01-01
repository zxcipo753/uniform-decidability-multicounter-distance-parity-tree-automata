module
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Finite.Sum
public import Mathlib.SetTheory.Cardinal.NatCard

@[expose] public section
namespace Parity

def Often (P : ℕ → Prop) := ∀ a, ∃ i ≥ a, P i

def Peak (p : ℕ → ℕ) (h : ℕ) :=
  (∃ a, ∀ i ≥ a, p i ≤ h) ∧ Often (fun i => p i = h)

def Wins (p : ℕ → ℕ) := ∃ h, h % 2 = 0 ∧ Peak p h

theorem peak_unique {p : ℕ → ℕ} {h k : ℕ} (a : Peak p h) (b : Peak p k) : h = k := by
  obtain ⟨⟨m, u⟩, v⟩ := a
  obtain ⟨⟨l, w⟩, z⟩ := b
  obtain ⟨i, hi, e⟩ := v l
  obtain ⟨j, hj, f⟩ := z m
  have := w i hi
  have := u j hj
  omega

theorem no_often {P : ℕ → Prop} (h : ¬ Often P) : ∃ a, ∀ i ≥ a, ¬ P i := by
  unfold Often at h
  push Not at h
  exact h

theorem wins_tail {p q : ℕ → ℕ} (a : ℕ) (eq : ∀ i ≥ a, p i = q (i-a)) :
    Wins p ↔ Wins q := by
  constructor
  · rintro ⟨h, e, ⟨m, u⟩, v⟩
    refine ⟨h, e, ⟨m, fun j hj => ?_⟩, fun j => ?_⟩
    · simpa [eq (j+a) (by omega)] using u (j+a) (by omega)
    · obtain ⟨i, hi, f⟩ := v (j+a)
      exact ⟨i-a, by omega, (eq i (by omega)).symm.trans f⟩
  · rintro ⟨h, e, ⟨m, u⟩, v⟩
    refine ⟨h, e, ⟨m+a, fun j hj => ?_⟩, fun j => ?_⟩
    · rw [eq j (by omega)]
      exact u _ (by omega)
    · obtain ⟨i, hi, f⟩ := v j
      exact ⟨i+a, by omega, by simpa [eq (i+a) (by omega)] using
        (show q i = h from f)⟩

theorem wins_congr {p q : ℕ → ℕ} (a : ℕ) (eq : ∀ i ≥ a, p i = q i) :
    Wins p ↔ Wins q := by
  let r := fun i => q (i+a)
  exact (wins_tail (q := r) a (fun i hi => by simp [r, Nat.sub_add_cancel hi, eq i hi])).trans
    (wins_tail (p := q) (q := r) a (fun i hi => by simp [r, Nat.sub_add_cancel hi])).symm

variable {D S Q R : Type} {i j : ℕ}

def cursor (i j : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => if cursor i j n + 1 = j then i else cursor i j n + 1

theorem cursor_bounds (h : i < j) (n : ℕ) :
    cursor i j n < j ∧ min i n ≤ cursor i j n := by
  induction n with
  | zero => simp [cursor]; omega
  | succ n ih => rw [cursor]; split <;> omega

theorem cursor_hit (h : i < j) {m : ℕ} (lo : i ≤ m) (hi : m < j) :
    Often (fun n => cursor i j n = m) := by
  have walk : ∀ a k, cursor i j a + k < j →
      cursor i j (a+k) = cursor i j a + k := by
    intro a k
    induction k with
    | zero => simp
    | succ k ih =>
      intro e
      rw [← Nat.add_assoc, cursor, ih (by omega)]
      split <;> omega
  intro a
  let k := j - 1 - cursor i j a
  have b := (cursor_bounds h a).1
  have e : cursor i j (a+k+1) = i := by
    rw [cursor, walk a k (by unfold k; omega)]
    split
    · rfl
    · unfold k at *
      omega
  refine ⟨a+k+1+(m-i), by omega, ?_⟩
  change cursor i j (a+k+1+(m-i)) = m
  rw [walk _ _ (by omega)]
  omega
end Parity
