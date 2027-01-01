module
public import Parity.MacroTable
public import Parity.AlternatingGame

@[expose] public section
namespace Parity

variable {S Q O R Y : Type} {k d n W : ℕ} {A : TreeAut S Q O R k d}

-- A width bound for any presentation of the serial sites. Only the
-- ordinary order and the local copy are needed at the original nodes.
theorem serial_compression [Nonempty R] (hk : 0 < k) (wp : 0 < W)
    (width : Narrow (Site.node (Q := Q) (k := k)) (fun _ => True) W)
    (write : OrderMap k × Fin (copies k W d) → Y)
    (read : Y → OrderMap k × Fin (copies k W d)) (back : ∀ a, read (write a) = a)
    (j₀ : Y) (n : ℕ) : Compression A j₀ n (H k W d n) := by
  intro t fail
  rw [H,ite_eq_right hk.ne'] at fail
  obtain ⟨tree,bd⟩ := serial_tree A t
  obtain ⟨lev,bare⟩ := serial_levels hk A t
  obtain ⟨_,_,T,V,defend,init⟩ := simultaneous_response tree width wp bd bare lev
    (le_refl (responseCap k W d n))
  obtain ⟨i,atRoot⟩ := init _ (serial_defender fail)
  exact batch_builder hk defend i atRoot write read back j₀

variable [Fintype Q]

def slotCount (Q : Type) [Fintype Q] (k d : ℕ) :=
  if k = 0 then 1 else serialWidth Q k * copies k (serialWidth Q k) d

theorem slot_pos (A : TreeAut S Q O R k d) : 0 < slotCount Q k d := by
  have nonempty : Nonempty (SiteIndex Q k) :=
    ⟨siteIndex (idleSite [] A.start (initialOrder k))⟩
  have w : 0 < serialWidth Q k := Fintype.card_pos
  unfold slotCount
  split
  · exact Nat.zero_lt_one
  · exact Nat.mul_pos w (copies_pos w _ _)

def rootSlot (A : TreeAut S Q O R k d) : Fin (slotCount Q k d) := ⟨0,slot_pos A⟩

-- Corollary 6, with the same initial index at all caps and on all trees.
theorem uniform_compression [Nonempty R] (A : TreeAut S Q O R k d)
    (j₀ : Fin (slotCount Q k d)) (n : ℕ) :
    Compression A j₀ n (H k (serialWidth Q k) d n) := by
  classical
  by_cases empty : k = 0
  · subst k
    exact zero_compression _ _ _
  have nonempty : Nonempty (SiteIndex Q k) :=
    ⟨siteIndex (idleSite [] A.start (initialOrder k))⟩
  let W := serialWidth Q k
  have w : 0 < W := Fintype.card_pos
  let K := copies k W d
  have kp : 0 < K := copies_pos w k d
  let encode : (SiteIndex Q k × Fin K) ≃ Fin (slotCount Q k d) :=
    Fintype.equivFinOfCardEq (by simp [slotCount,empty,serialWidth,K,W])
  let send := fun s : OrderMap k × Fin K =>
    encode (siteIndex (idleSite [] A.start s.1),s.2)
  have inj : Function.Injective send := by
    rintro ⟨o,i⟩ ⟨p,j⟩ eq
    obtain ⟨a,b⟩ := Prod.mk.inj (encode.injective eq)
    exact Prod.ext (order_inj (congrArg (fun z : SiteIndex Q k => z.2.1) a)) b
  have : Nonempty (OrderMap k × Fin K) := ⟨initialOrder k,⟨0,kp⟩⟩
  exact serial_compression (Nat.pos_of_ne_zero empty) w (serial_width _)
    send (Function.invFun send) (Function.leftInverse_invFun inj) j₀ n

theorem uniform_upper [Nonempty R] {j₀ : Fin (slotCount Q k d)} (win : J A j₀ n) :
    Universal A (H k (serialWidth Q k) d n) :=
  (announcement (Or.inl win) (uniform_compression A j₀ n)).2 win

theorem monitored_uniform [Nonempty R] (A : TreeAut S Q O R k d)
    (monitors : ∀ n, FixedMonitor A (rootSlot A) n) :
    (∃ b, Universal A b) ↔ ∃ n, J A (rootSlot A) n :=
  ⟨fun ⟨b,h⟩ => ⟨b,announcement_lower (monitors b) h⟩,
    fun ⟨_,h⟩ => ⟨_,uniform_upper h⟩⟩

theorem paired_uniform_upper [Nonempty R] {Z U V : Type} [Nonempty V] {l e m : ℕ}
    {B : TreeAut S Z U V l e} {j₀ : Fin (slotCount Q k d)}
    (enc : BVec l m → Y) (dec : Y → BVec l m) (inv : ∀ v, dec (enc v) = v)
    (win : pairedWin A B j₀ (enc (pack m 0)) m n) :
    ∀ t, D B t m → D A t (H k (serialWidth Q k) d n) :=
  paired_upper (uniform_compression A j₀ n) enc dec inv win

end Parity
