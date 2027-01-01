module
public import Parity.Coverage
public import Mathlib.SetTheory.Cardinal.NatCard

@[expose] public section
namespace Parity

variable {M : Type} [Monoid M] {u v p q : M}

theorem left_divisor [Finite M] (pu : p*u = p) (h : Below u p) : ∃ a, u = a*p := by
  obtain ⟨a,b,h⟩ := h
  let I := {x : M // ∃ y, x = y*p}
  let f : I → I := fun x => ⟨x.val*a*p,_,rfl⟩
  have inv : ∀ x : I, (f x).val*b = x.val := by
    rintro ⟨x,y,rfl⟩
    change y*p*a*p*b = y*p
    rw [mul_assoc _ p b,mul_assoc,← mul_assoc a,← h,mul_assoc,pu]
  have inj : Function.Injective f := fun x y e =>
    Subtype.ext ((inv x).symm.trans ((congrArg (fun z : I => z.val*b) e).trans (inv y)))
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective inj ⟨a*p,a,rfl⟩
  obtain ⟨z,hz⟩ := x.property
  exact ⟨z,h.trans (by rw [← show (f x).val = a*p from congrArg Subtype.val hx,
    inv,hz])⟩

theorem right_divisor [Finite M] (uq : u*q = q) (h : Below u q) : ∃ b, u = q*b := by
  obtain ⟨a,b,h⟩ := h
  let I := {x : M // ∃ y, x = q*y}
  let f : I → I := fun x => ⟨q*(b*x.val),_,rfl⟩
  have inv : ∀ x : I, a*(f x).val = x.val := by
    rintro ⟨x,y,rfl⟩
    change a*(q*(b*(q*y))) = q*y
    rw [← mul_assoc,← mul_assoc,← h,← mul_assoc,uq]
  have inj : Function.Injective f := fun x y e =>
    Subtype.ext ((inv x).symm.trans ((congrArg (fun z : I => a*z.val) e).trans (inv y)))
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective inj ⟨q*b,b,rfl⟩
  obtain ⟨z,hz⟩ := x.property
  exact ⟨z,h.trans (by rw [mul_assoc,← show (f x).val = q*b from
    congrArg Subtype.val hx,inv,hz])⟩

def bridge (p q u : M) := p*u = p ∧ u*q = q ∧ Below u p ∧ Below u q

theorem unique_bridge [Finite M] (x : bridge p q u) (y : bridge p q v) : u = v := by
  obtain ⟨a,A⟩ := left_divisor x.1 x.2.2.1
  obtain ⟨b,B⟩ := right_divisor y.2.1 y.2.2.2
  calc
    u = u*v := by rw [A,mul_assoc,y.1]
    _ = v := by rw [B,← mul_assoc,x.2.1]

theorem bridge_idem [Finite M] (x : bridge p q u) : u*u = u := by
  obtain ⟨a,A⟩ := left_divisor x.1 x.2.2.1
  calc
    u*u = a*p*u := congrArg (· * u) A
    _ = u := by rw [mul_assoc,x.1,← A]

-- Finite lists are indexed on [0,N). All data beyond N are immaterial.
def interval (x : ℕ → M) (i : ℕ) : ℕ → M
  | 0 => 1
  | j+1 => if i ≤ j then interval x i j * x j else 1

variable {i j k N : ℕ} {x : ℕ → M}

theorem empty_interval (x : ℕ → M) (i : ℕ) : interval x i i = 1 := by
  cases i <;> simp [interval]

theorem interval_one (x : ℕ → M) (i : ℕ) : interval x i (i+1) = x i := by
  simp [interval,empty_interval]

theorem split_interval (x : ℕ → M) (ij : i ≤ j) (jk : j ≤ k) :
    interval x i k = interval x i j * interval x j k := by
  induction k, jk using Nat.le_induction with
  | base => simp [empty_interval]
  | succ k h ih => simp only [interval,ij.trans h,h,↓reduceIte,ih,mul_assoc]

def InClass (x : ℕ → M) (N : ℕ) :=
  ∀ a < N, Below (x a) (interval x 0 N)

theorem factor_below (x : ℕ → M) (ij : i ≤ j) (jn : j ≤ N) :
    Below (interval x 0 N) (interval x i j) :=
  ⟨interval x 0 i,interval x j N,by rw [split_interval x (Nat.zero_le j) jn,
    split_interval x (Nat.zero_le i) ij]⟩

theorem factor_above (h : InClass x N) (ij : i < j) (jn : j ≤ N) :
    Below (interval x i j) (interval x 0 N) :=
  j_trans (y := x i) ⟨1,interval x (i+1) j,by
    rw [split_interval x (Nat.le_succ i) ij,interval_one,one_mul]⟩ (h _ (ij.trans_le jn))

def colour (x : ℕ → M) (N i : ℕ) := (interval x 0 i,interval x i N)

theorem colour_bridge (h : InClass x N) (ij : i < j) (jn : j ≤ N)
    (a : colour x N i = (p,q)) (b : colour x N j = (p,q)) :
    bridge p q (interval x i j) := by
  obtain ⟨l,r⟩ := Prod.mk.inj a
  obtain ⟨l',r'⟩ := Prod.mk.inj b
  have t := factor_above h ij jn
  refine ⟨?_,?_,j_trans t ?_,j_trans t ?_⟩
  · rw [← l,← split_interval x (Nat.zero_le i) ij.le,l',l]
  · rw [← r',← split_interval x ij.le jn,r,r']
  · rw [← l]; exact factor_below x (Nat.zero_le i) (ij.le.trans jn)
  · rw [← r']; exact factor_below x jn le_rfl

theorem cuts [Finite M] (h : InClass x N) (ij : i < j) (jn : j ≤ N)
    (a : colour x N i = (p,q)) (b : colour x N j = (p,q)) :
    interval x i j * interval x i j = interval x i j ∧
    ∀ s t, s < t → t ≤ N → colour x N s = (p,q) → colour x N t = (p,q) →
      interval x s t = interval x i j := by
  have z := colour_bridge h ij jn a b
  exact ⟨bridge_idem z,fun _ _ st tn c d => unique_bridge (colour_bridge h st tn c d) z⟩

end Parity
