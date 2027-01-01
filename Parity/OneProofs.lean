module
public import Parity.OneResources

@[expose] public section
namespace Parity
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 65536

variable {Q : Type} {k : ℕ} (P : Program Q k) (a tag : Bool)

theorem after_report (t : Tape k) (s : Runner (Pick k × Bool) (Opp k a))
    (h : List (Opp k a)) (r : Opp k a) (i : Fin 2)
    (f : Sum.inr i ∈ instructions (oneTree P a tag) t s h r)
    (l : List (Opp k a)) (u : Opp k a) :
    instructions (oneTree P a tag) t s (l ++ r :: h) u = [] := by
  let A := oneTree P a tag
  let pos := location (mixedPlain A) t s
  let ending := fun h => ∃ b, (pos h).2 = resultOf b
  have step (b : List (Opp k a)) (e : ending b) (d : Opp k a) :
      ending (d::b) ∧ instructions A t s b d = [] := by
    obtain ⟨v,ev⟩ := e
    have hv := (one_shape P a tag).2.2 (t (pos b).1) v (s b) d
    rw [← ev] at hv
    exact hv
  have reach : ending (l ++ r::h) := by
    induction l with
    | nil =>
      have hx := (one_shape P a tag).2.1 (t (pos h).1) (pos h).2 (s h) r
      change oneBatch (pos (r::h)).2 (instructions (oneTree P a tag) t s h r) at hx
      rcases hx with (e|e|e|e)|⟨v,_⟩
      all_goals first | exact v | simp [e,bothUp] at f
    | cons d l ih => exact (step _ ih d).1
  exact (step _ reach u).2

local instance oppFinite (a : Bool) (k : ℕ) : Fintype (Opp k a) := by
  cases a
  · exact inferInstanceAs (Fintype Bool)
  · exact inferInstanceAs (Fintype (Pick k))

local instance oppEq (a : Bool) (k : ℕ) : DecidableEq (Opp k a) := by
  cases a
  · exact inferInstanceAs (DecidableEq Bool)
  · exact inferInstanceAs (DecidableEq (Pick k))

local instance oppNonempty (a : Bool) (k : ℕ) : Nonempty (Opp k a) := ⟨mainReply a⟩

variable [Fintype Q] [DecidableEq Q]

theorem one_event_matrix :
    (∃ b, ∀ m, (decide (m < b) || mixedEqual (oneTree P true false) m b) = true) ↔
      ∃ l, ∀ j, EventAt P j → j ≤ l :=
  (mixed_stabilization (oneTree P true false)).symm.trans (alternating_reduction P).2.2

theorem one_halt_matrix :
    (∃ b, mixedUniversal (oneTree P false false) b = true) ↔
      ∃ n, instruction P (computation P n) = none :=
  (mixed_uniform (oneTree P false false)).symm.trans (uniform_reduction P).2.2

theorem one_tag_matrix :
    (∃ b, ∀ m, (decide (m < b) || mixedEqual (oneTree P false true) m b) = true) ↔
      ∃ n, instruction P (computation P n) = none :=
  (mixed_stabilization (oneTree P false true)).symm.trans (tag_reduction P).2.2.2.2.2

end Parity
