module
public import Parity.UniformCompression

@[expose] public section
namespace Parity

theorem any_width_slots {S Q O R : Type} {k d W : ℕ} [Nonempty R]
    (A : TreeAut S Q O R k d) (hk : 0 < k)
    (width : Narrow (Site.node (Q := Q) (k := k)) (fun _ => True) W)
    (j₀ : Fin (W * copies k W d)) (n : ℕ) :
    Compression A j₀ n (H k W d n) := by
  classical
  let D := bundle (Site.node (Q := Q) (k := k)) (fun _ => True) []
  let : Fintype D := (width []).1.fintype
  have bound : Fintype.card D ≤ W := by
    have h : D.ncard ≤ W := (width []).2
    change Nat.card D ≤ W at h
    rwa [Nat.card_eq_fintype_card] at h
  let J := D × Fin (copies k W d)
  let : Fintype J := inferInstanceAs (Fintype (D × Fin (copies k W d)))
  have cap : Fintype.card J ≤ W * copies k W d := by
    rw [show Fintype.card J = Fintype.card D * copies k W d by simp [J]]
    exact Nat.mul_le_mul_right _ bound
  have w : 0 < W := Nat.pos_of_ne_zero (fun e => by have := j₀.isLt; simp [e] at this)
  let slot : OrderMap k × Fin (copies k W d) → J := fun s =>
    (⟨idleSite [] A.start s.1,rfl,trivial⟩,s.2)
  have inj : Function.Injective slot := by
    intro s t h
    exact Prod.ext (congrArg (fun a : J => a.1.val.order) h) (congrArg (fun a : J => a.2) h)
  let embed := fun a => Fin.castLE cap (Fintype.equivFin J (slot a))
  have hi : Function.Injective embed :=
    fun _ _ h => inj ((Fintype.equivFin J).injective (Fin.ext (congrArg (fun i : Fin (W * copies k W d) => i.val) h)))
  let : Nonempty (OrderMap k × Fin (copies k W d)) :=
    ⟨initialOrder k,⟨0,copies_pos w _ _⟩⟩
  exact serial_compression hk w width embed (Function.invFun embed)
    (Function.leftInverse_invFun hi) j₀ n

end Parity
