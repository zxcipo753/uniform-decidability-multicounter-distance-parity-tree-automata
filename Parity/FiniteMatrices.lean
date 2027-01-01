module
public import Parity.OnlinePolicy

@[expose] public section
namespace Parity

-- An executable finite presentation of the entire profile monoid.
abbrev Bits (Q L : Type) := Q → Q → L → Bool
variable {Q L : Type}

def interpret (b : Bits Q L) : Mat Q L := ⟨fun p q u => b p q u = true⟩

theorem interpret_injective : Function.Injective (interpret (Q := Q) (L := L)) := by
  intro a b e
  funext p q u
  have eq := congrArg (fun m : Mat Q L => m.edge p q u) e
  exact Bool.eq_iff_iff.mpr (Iff.of_eq eq)

noncomputable def bitEquiv (Q L : Type) : Bits Q L ≃ Mat Q L := by
  classical
  exact Equiv.ofBijective interpret ⟨interpret_injective,fun m =>
    ⟨fun p q u => decide (m.edge p q u),mat_ext (by simp [interpret])⟩⟩

variable [Fintype Q] [Fintype L] [DecidableEq Q] [DecidableEq L] [SemilatticeSup L] [OrderBot L]

def bitUnit : Bits Q L := fun p q u => decide (p = q ∧ u = ⊥)

def bitProd (a b : Bits Q L) : Bits Q L :=
  fun p q l => decide (∃ z u v, a p z u = true ∧ b z q v = true ∧ l = u ⊔ v)

omit [Fintype Q] [Fintype L] in
theorem unit_spec : interpret (bitUnit (Q := Q) (L := L)) = 1 := by
  apply mat_ext
  intro p q u
  exact decide_eq_true_iff

omit [DecidableEq Q] in
theorem bit_product (a b : Bits Q L) : interpret (bitProd a b) = interpret a * interpret b := by
  apply mat_ext
  intro p q u
  exact decide_eq_true_iff

def bitLoops (P : L → Bool) (a : Bits Q L) : Bits Q L :=
  fun p q u => decide (p = q) && a p q u && P u

def bitSharp (P : L → Bool) (a : Bits Q L) := bitProd (bitProd a (bitLoops P a)) a

theorem bit_sharp (P : L → Bool) (a : Bits Q L) :
    interpret (bitSharp P a) = sharp (fun u => P u = true) (interpret a) := by
  have loop : interpret (bitLoops P a) = loops (fun u => P u = true) (interpret a) := by
    apply mat_ext
    intro p q u
    simp [interpret,bitLoops,loops,and_assoc]
  rw [bitSharp,bit_product,bit_product,loop]
  rfl

-- Wrap the function type to avoid its pointwise multiplication.
structure BinaryMat (Q L : Type) where
  bits : Bits Q L

def decode (x : BinaryMat Q L) := interpret x.bits

omit [Fintype Q] [Fintype L] [DecidableEq Q] [DecidableEq L] [SemilatticeSup L] [OrderBot L] in
theorem decode_injective : Function.Injective (decode (Q := Q) (L := L)) := by
  rintro ⟨a⟩ ⟨b⟩ e
  exact congrArg BinaryMat.mk (interpret_injective e)

def binaryEquiv (Q L : Type) : Bits Q L ≃ BinaryMat Q L :=
  ⟨BinaryMat.mk,BinaryMat.bits,fun _ => rfl,fun _ => rfl⟩

instance binaryFinite : Fintype (BinaryMat Q L) := Fintype.ofEquiv _ (binaryEquiv Q L)
instance binaryEq : DecidableEq (BinaryMat Q L) :=
  fun a b => decidable_of_iff (a.bits = b.bits)
    ⟨fun e => congrArg BinaryMat.mk e,congrArg BinaryMat.bits⟩

instance binaryMonoid : Monoid (BinaryMat Q L) where
  one := ⟨bitUnit⟩
  mul a b := ⟨bitProd a.bits b.bits⟩
  one_mul a := decode_injective (show interpret (bitProd bitUnit a.bits) = interpret a.bits by
    rw [bit_product,unit_spec,one_mul])
  mul_one a := decode_injective (show interpret (bitProd a.bits bitUnit) = interpret a.bits by
    rw [bit_product,unit_spec,mul_one])
  mul_assoc a b c := decode_injective (show interpret (bitProd (bitProd a.bits b.bits) c.bits) =
      interpret (bitProd a.bits (bitProd b.bits c.bits)) by simp only [bit_product,mul_assoc])

theorem bit_order (a b : BinaryMat Q L) : Below a b ↔ Below (decode a) (decode b) := by
  have mult : ∀ x y : BinaryMat Q L, decode (x*y) = decode x * decode y :=
    fun _ _ => bit_product _ _
  constructor
  · rintro ⟨u,v,rfl⟩
    exact ⟨_,_,by rw [mult,mult]⟩
  rintro ⟨u,v,h⟩
  obtain ⟨s,rfl⟩ := (bitEquiv Q L).surjective u
  obtain ⟨t,rfl⟩ := (bitEquiv Q L).surjective v
  exact ⟨⟨s⟩,⟨t⟩,decode_injective (by rw [mult,mult]; exact h)⟩

omit [SemilatticeSup L] [OrderBot L] in
theorem matrix_card :
    Nat.card (Mat Q L) = Fintype.card (BinaryMat Q L) := by
  rw [← Nat.card_congr (bitEquiv Q L),Nat.card_eq_fintype_card]
  exact Fintype.card_congr (binaryEquiv Q L)

variable {C : Type} [Fintype C] [DecidableEq C]

def derivedBound (Q C : Type) [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C]
    (r q m : ℕ) := 2*(m+1)*
      (max (3*(q+1)) (5^(Fintype.card (BinaryMat Q (Label C r))^2)+1))^m

theorem derived_bound (r q m : ℕ) :
    derivedBound Q C r q m = 2*(m+1)*stageCost Q C r q m := by
  unfold derivedBound stageCost baseCost Letter
  rw [matrix_card]

end Parity
