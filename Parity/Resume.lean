module
public import Parity.QueueDevice

@[expose] public section
namespace Parity
open scoped Classical
variable {Q C : Type} {r m a : ℕ} [Fintype Q] [Fintype C]
    {L : ClassList (Letter Q C r) m}
    {P : ℕ → Buffers (Letter Q C r)} {U : ℕ → ℕ → Block (Letter Q C r)}
    {D : ℕ → ℕ}

-- A prefix has no assumptions about how its earlier shortenings were chosen.
-- The arbitrary values of P, U and D after time a are never used.
def LegalPrefix [DecidableEq (Letter Q C r)] (L : ClassList (Letter Q C r) m)
    (P : ℕ → Buffers (Letter Q C r)) (U : ℕ → ℕ → Block (Letter Q C r))
    (D : ℕ → ℕ) (a : ℕ) :=
  (∀ i, P 0 i = []) ∧ ∀ t < a,
    (D t < m ∧ Cascade (P t) (P (t+1)) (U t) (D t)) ∧
    (∀ i < D t, permitted L i (summaries (P t i ++ [U t i])) (some (U t (i+1)).1)) ∧
    permitted L (D t) (summaries (P t (D t) ++ [U t (D t)])) none

noncomputable def resumed (L : ClassList (Letter Q C r) m) (P : ℕ → Buffers (Letter Q C r))
    (a : ℕ) (w : ℕ → Letter Q C r) : ℕ → Buffers (Letter Q C r)
  | 0 => P 0
  | t+1 => if t < a then P (t+1) else tickQueue L 3 (resumed L P a w t) (w t)

noncomputable def resumeRow (L : ClassList (Letter Q C r) m) (B : Buffers (Letter Q C r))
    (x : Letter Q C r) : ChoiceRow (Letter Q C r) m :=
  (⟨_,(cascade_step L 3 B x).1⟩,fun j => (arrivals L 3 B x j.val).1)

theorem resume_causal (L : ClassList (Letter Q C r) m) (P : ℕ → Buffers (Letter Q C r))
    (a : ℕ) {u w : ℕ → Letter Q C r} {t : ℕ} (same : ∀ i ≤ t, a ≤ i → u i = w i) :
    a ≤ t → resumeRow L (resumed L P a u t) (u t) = resumeRow L (resumed L P a w t) (w t) := by
  intro atTime
  have eq : ∀ j ≤ t, resumed L P a u j = resumed L P a w j := by
    intro j
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih =>
      intro le
      rw [resumed,resumed]
      by_cases lt : j < a
      · rw [ite_eq_left lt,ite_eq_left lt]
      · rw [ite_eq_right lt,ite_eq_right lt,ih (by omega),same j (by omega) (by omega)]
  rw [eq t le_rfl,same t le_rfl atTime]

variable [DecidableEq (Letter Q C r)]

theorem resume_any_prefix (h : LegalPrefix L P U D a) (w : ℕ → Letter Q C r) :
    let B := resumed L P a w
    let V := fun t => if t < a then U t else arrivals L 3 (B t) (w t)
    let E := fun t => if t < a then D t else stopIndex L 3 (B t) (w t)
    (∀ t ≤ a, B t = P t) ∧
    (∀ t ≥ a, V t 0 = (w t,[w t]) ∧ E t = (resumeRow L (B t) (w t)).1.val ∧
      ∀ j : Fin m, (V t j.val).1 = (resumeRow L (B t) (w t)).2 j) ∧
    LegalQueues L B V E ∧ StageFair E (stableNumber L) m := by
  intro B V E
  have before : ∀ t ≤ a, B t = P t := by
    rintro (_|i) hi
    · rfl
    · change resumed L P a w (i+1) = _
      rw [resumed,ite_eq_left (show i < a from hi)]
  have restart : ∀ t ≥ a, B (t+1) = tickQueue L 3 (B t) (w t) ∧
      E t = stopIndex L 3 (B t) (w t) :=
    fun t l => ⟨by change resumed L P a w (t+1) = _; rw [resumed,ite_eq_right (Nat.not_lt.mpr l)],
      ite_eq_right (Nat.not_lt.mpr l)⟩
  have legal : LegalQueues L B V E := by
    refine ⟨⟨h.1,?_⟩,?_,?_⟩
    · intro t
      by_cases lt : t < a
      · simp only [E,V,ite_eq_left lt,before t lt.le,before (t+1) lt]
        exact (h.2 t lt).1
      · rw [(restart t (by omega)).1,(restart t (by omega)).2,show V t = arrivals L 3 (B t) (w t) from ite_eq_right lt]
        exact cascade_step L 3 (B t) (w t)
    · intro t i lt
      by_cases prior : t < a
      · simp only [E,V,ite_eq_left prior,before _ prior.le] at lt ⊢
        exact (h.2 t prior).2.1 i lt
      · simp only [E,V,ite_eq_right prior] at lt ⊢
        have s : sendNow L 3 i (fullList L 3 (B t) (w t) i) :=
          not_not.mp (Nat.find_min (stop_exists L 3 (B t) (w t)) lt)
        exact policy_permitted le_rfl s
    · intro t
      by_cases lt : t < a
      · simp only [E,V,ite_eq_left lt,before _ lt.le]
        exact (h.2 t lt).2.2
      · simp only [E,V,ite_eq_right lt]
        apply keep_iff.mpr
        have stop := Nat.find_spec (stop_exists L 3 (B t) (w t))
        exact by_contra fun ne => stop (Or.inl ne)
  refine ⟨before,?_,legal,fair_resumption (w := w) (a := a) legal restart⟩
  intro t l
  rw [show V t = arrivals L 3 (B t) (w t) from ite_eq_right (Nat.not_lt.mpr l),
    (restart t l).2]
  exact ⟨rfl,rfl,fun _ => rfl⟩

end Parity
