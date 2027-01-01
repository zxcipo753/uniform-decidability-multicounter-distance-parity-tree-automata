module
public import Parity.Paths

@[expose] public section
namespace Parity

-- Levels are numbered from zero. Coordinates outside [0,k) are unused.
abbrev Digits := ℕ → ℕ

def inc (v : Digits) (i : ℕ) : Digits :=
  fun j => if j < i then v j else if j = i then v i + 1 else 0

def clear (v : Digits) (i : ℕ) : Digits := fun j => if j < i then v j else 0

def space (b : ℕ) (v : Digits) : ℕ → ℕ
  | 0 => 0
  | j+1 => space b v j * (b+1) + (b - v j)

def cap (k b : ℕ) := (b+1)^k - 1

variable {v w : Digits} {b k i j : ℕ}

theorem space_bound (b : ℕ) (v : Digits) (j : ℕ) : space b v j < (b+1)^j := by
  induction j with
  | zero => simp [space]
  | succ j ih =>
    have a := Nat.mul_le_mul_right (b+1) (Nat.succ_le_of_lt ih)
    rw [Nat.succ_mul] at a
    rw [space,Nat.pow_succ]
    omega

theorem space_congr (b : ℕ) (same : ∀ t < j, v t = w t) :
    space b v j = space b w j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [space,same j (Nat.lt_succ_self _),ih (fun t l => same t (by omega))]

theorem space_inc (lt : v i < b) (ij : i < j) :
    space b (inc v i) j < space b v j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [space,space]
    by_cases eq : i = j
    · subst j
      rw [space_congr (v := inc v i) (w := v) b (fun t l => by simp [inc,l])]
      simp only [inc,lt_self_iff_false,↓reduceIte]
      omega
    · have h := Nat.mul_le_mul_right (b+1) (Nat.succ_le_of_lt (ih (by omega)))
      rw [Nat.succ_mul] at h
      omega

-- Reserve all shorter stretches, and count only increments of the
-- monitored digit in the current stretch.
def remaining (b : ℕ) (v : Digits) (i : ℕ) :=
  cap i b + space b v i * b + (b-v i)

theorem remaining_bound (b : ℕ) (v : Digits) (i : ℕ) :
    remaining b v i ≤ cap (i+1) b := by
  have e := Nat.mul_le_mul_right b (Nat.succ_le_of_lt (space_bound b v i))
  rw [Nat.succ_mul] at e
  have := space_bound b v i
  unfold remaining cap
  rw [Nat.pow_succ,Nat.mul_add,Nat.mul_one]
  omega

theorem cap_mono (b : ℕ) (ij : i ≤ j) : cap i b ≤ cap j b :=
  Nat.sub_le_sub_right (Nat.pow_le_pow_right (Nat.succ_pos _) ij) _

theorem remaining_inc (lt : v i < b) (j : ℕ) :
    remaining b (inc v i) j ≤ remaining b v j ∧
    (i = j → remaining b (inc v i) j < remaining b v j) := by
  unfold remaining
  by_cases u : i < j
  · have h := Nat.mul_le_mul_right b (Nat.succ_le_of_lt (space_inc lt u))
    rw [Nat.succ_mul] at h
    omega
  · rw [space_congr (v := inc v i) (w := v) (j := j) b
      (fun t l => by simp [inc,show t < i by omega])]
    by_cases e : i = j
    · subst j
      simp only [inc,lt_self_iff_false,↓reduceIte]
      omega
    · simp [inc,show j < i by omega,e]

def moveLast (k i j : ℕ) := if j = i then k-1 else if i < j then j-1 else j

theorem remaining_clear (v : Digits) (b : ℕ) (ne : j ≠ i) :
    remaining b (clear v i) (moveLast k i j) ≤ remaining b v j := by
  unfold moveLast
  rw [ite_eq_right ne]
  split
  · have h := remaining_bound b (clear v i) (j-1)
    rw [Nat.sub_add_cancel (show 1 ≤ j by omega)] at h
    exact h.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  · unfold remaining
    rw [space_congr (v := clear v i) (w := v) (j := j) b
      (fun t l => by simp [clear,show t < i by omega])]
    simp [clear,show j < i by omega]

-- A reset moves the chosen name to the end and deletes its old place.

structure OrderMap (k : ℕ) where
  pos : Fin k → ℕ
  bound : ∀ a, pos a < k
  inj : Function.Injective pos

def initialOrder (k : ℕ) : OrderMap k := ⟨Fin.val,Fin.isLt,Fin.val_injective⟩

def reorder (o : OrderMap k) (a : Fin k) : OrderMap k where
  pos z := moveLast k (o.pos a) (o.pos z)
  bound z := by
    have := o.bound a
    have := o.bound z
    unfold moveLast
    split_ifs <;> omega
  inj := by
    intro y z eq
    apply o.inj
    have := o.bound a
    have := o.bound y
    have := o.bound z
    simp only [moveLast] at eq
    split_ifs at eq <;> omega

end Parity
