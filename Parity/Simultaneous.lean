module
public import Parity.RegisterProduct

@[expose] public section
namespace Parity

theorem response_induction (h : ℕ) : AtWidth h := by
  induction h with
  | zero =>
    intro X A R B _ E loc d W n N _ _ _ bd bare lev room
    exact no_levels bd bare (lev.1 rfl) room W
  | succ h ih =>
    intro X A R B _ E loc d W n N tree width wp bd bare lev room
    have tr : ChildTree (augment E d) (fun z => loc z.1) :=
      fun _ _ _ _ o g => tree _ _ _ _ o (product_destination g).1
    have pr : BoundedPriorities (augment E d) d :=
      fun _ _ _ _ o g => bd _ _ _ _ o (product_destination g).1
    have ends : BareEnds (augment E d) :=
      fun _ _ _ _ o g => bare _ _ _ _ o (product_destination g).1
    have limit : MarkRange (augment E d) (d+1) := by
      intro x u r y o g _
      exact Nat.lt_succ_of_le (max_le (Nat.le_of_lt_succ x.2.isLt) (pr _ _ _ _ o g))
    exact erase_register (mark_response tr (product_width width d)
      (Nat.mul_pos (Nat.succ_pos d) wp) pr ends (product_levels lev d) ih
      (product_registered bd) limit room)

variable {X A R B : Type} {E : Arena X A R} {N n d h W e a : ℕ}
  {loc : X → List B} {reg : X → ℕ}

-- Theorem 3. Neither the table nor the number of slots depends on the
-- incoming numerical vector. All fresh winning starts use this one table.
theorem simultaneous_response [Nonempty R] (tree : ChildTree E loc)
    (width : Narrow loc (fun _ => True) W) (wp : 0 < W) (bd : BoundedPriorities E d)
    (bare : BareEnds E) (lev : Levels E h) (room : responseCap h W d n ≤ N) :
    n ≤ responseCap h W d n ∧ 0 < copies h W d ∧ Follow E N n (copies h W d) :=
  ⟨response_ge wp h d n,copies_pos wp h d,response_induction h tree width wp bd bare lev room⟩

-- Lemma 5. W is the width after adding the reset register. For the
-- remaining marks 0 through e-1, the two recurrences start one level down.
theorem full_segment [Nonempty R] (tree : ChildTree E loc)
    (width : Narrow loc (fun _ => True) W) (wp : 0 < W) (bd : BoundedPriorities E d)
    (bare : BareEnds E) (lev : Levels E (h+1)) (registered : Registered E e reg)
    (room : a + markCap W e (responseCap h W d n) + 1 ≤ N) (s : Bool) (θ : Rank) :
    SegmentGraph E n (markWidth W e (2*copies h W d)) e
      (fun x => Under E N e s θ x a)
      (guarantees E N e s θ (a + markCap W e (responseCap h W d n) + 1)) := by
  apply segment room
  intro U
  apply mark_response (E := stop E e U) (j := e) (fun _ _ _ _ o g => tree _ _ _ _ o (stop_dest g))
    width wp (fun _ _ _ _ o g => bd _ _ _ _ o (stop_dest g))
    (fun _ _ _ _ o g => bare _ _ _ _ o (stop_dest g)) (stop_levels lev e U)
    (response_induction h) (smaller_register registered U) _ le_rfl
  intro x u r y o g rs
  exact lt_of_le_of_ne (reset_bound (E := E) registered o (stop_dest (E := E) g) rs)
    (erased_mark (E := E) (U := U) g rs)

end Parity
