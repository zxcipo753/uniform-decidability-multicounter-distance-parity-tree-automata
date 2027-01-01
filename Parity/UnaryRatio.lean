module
public import Parity.Transfers

@[expose] public section
namespace Parity

variable {D W : ℕ}

def divideStep (q : Fin D) (W : ℕ) : Fin D × ℕ :=
  if h : q.val+1 < D then (⟨q.val+1,h⟩,0) else (⟨0,by have := q.isLt; omega⟩,W)

def ratio (pos : 0 < D) (W : ℕ) (g : ℕ → Bool) : Unary (Fin D) :=
  ⟨⟨0,pos⟩,fun q => divideStep q W,fun q =>
    if g q.val = true ∧ D ∣ q.val * W then some (q.val*W/D) else none⟩

theorem ratio_scan (pos : 0 < D) (W : ℕ) (g : ℕ → Bool) (x : ℕ) :
    let z := scanUnary (ratio pos W g) x
    ∃ j, x = z.1.val + D*j ∧ z.2 = W*j := by
  induction x with
  | zero => exact ⟨0,by simp [scanUnary,ratio],by simp [scanUnary]⟩
  | succ x ih =>
    let z := scanUnary (ratio pos W g) x
    obtain ⟨j,h,e⟩ := ih
    change x = z.1.val + D*j at h
    change z.2 = W*j at e
    change ∃ i, x+1 = (divideStep z.1 W).1.val + D*i ∧ z.2 + (divideStep z.1 W).2 = W*i
    by_cases l : z.1.val+1 < D
    · refine ⟨j,?_⟩
      simp only [divideStep,dite_eq_left l]; omega
    refine ⟨j+1,?_⟩
    have := z.1.isLt
    simp only [divideStep,dite_eq_right l,Nat.mul_add,Nat.mul_one]; omega

theorem ratio_output (pos : 0 < D) (W : ℕ) (g : ℕ → Bool) (x y : ℕ) :
    outputOf (ratio pos W g) x = some y ↔ g (x % D) = true ∧ y * D = x * W := by
  let z := scanUnary (ratio pos W g) x
  obtain ⟨j,h,e⟩ := ratio_scan pos W g x
  change x = z.1.val + D*j at h
  change z.2 = W*j at e
  have r : x % D = z.1.val := by rw [h,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt z.1.isLt]
  have v : x*W = z.1.val*W + z.2*D := by
    rw [h,e,Nat.add_mul]
    congr 1; ac_rfl
  rw [r,v]
  change (if g z.1.val = true ∧ D ∣ z.1.val * W then some (z.1.val*W/D)
    else none).map (fun i => z.2+i) = some y ↔ _
  constructor
  · split
    · rename_i a
      intro eq
      have f : z.2+z.1.val*W/D = y := Option.some.inj eq
      rw [← f,Nat.add_mul,Nat.div_mul_cancel a.2]
      exact ⟨a.1,Nat.add_comm _ _⟩
    simp
  rintro ⟨a,b⟩
  have div : D ∣ z.1.val * W :=
    (Nat.dvd_add_iff_left (Nat.dvd_mul_left D z.2)).mpr (b ▸ Nat.dvd_mul_left D y)
  rw [ite_eq_left (And.intro a div),Option.map_some]
  apply congrArg some
  apply Nat.mul_right_cancel pos
  rw [Nat.add_mul,Nat.div_mul_cancel div,b,Nat.add_comm]

end Parity
