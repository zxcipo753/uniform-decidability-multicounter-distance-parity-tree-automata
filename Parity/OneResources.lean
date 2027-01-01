module
public import Parity.AltReduction
public import Parity.NDReduction

@[expose] public section
namespace Parity
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 65536

variable {Q : Type} {k : ℕ} (P : Program Q k) (a tag : Bool)

def oneBatch (p : Phase Q k) (c : List (Command 2)) :=
  (c = [] ∨ c = [.inl (.add 0)] ∨ c = [.inl (.add 1)] ∨ c = bothUp) ∨
  ((∃ b, p = resultOf b) ∧ (c = [.inr 0] ∨ c = testNow true ∨ c = testNow false))

theorem counted_batch (p : Phase Q k) (l : Lens k) (u : Fin k → Fin 3) :
    oneBatch p (counted l u) := by
  rcases l with _|⟨r,b⟩
  · exact Or.inl (.inr (.inl rfl))
  cases b <;> simp only [counted,Bool.false_eq_true,↓reduceIte] <;>
    split_ifs <;> simp [oneBatch]

theorem scan_batch (x : Option (Flags k)) (s : Pick k) (d : Bool) (p : Phase Q k) :
    oneBatch (scanMove P a tag x s d p).1 (scanMove P a tag x s d p).2 := by
  rcases p with _|⟨⟨q,l⟩|⟨b|b⟩⟩
  · simp only [scanMove]; split <;> exact Or.inl (.inl rfl)
  · cases x with
    | none =>
      cases l
      · exact Or.inr ⟨⟨!a || P.event q,rfl⟩,Or.inl rfl⟩
      · exact Or.inl (.inl rfl)
    | some z =>
      simp only [scanMove]
      split
      · exact Or.inl (.inl rfl)
      simp only [advanceScan]
      split
      · exact Or.inl (.inl rfl)
      · exact counted_batch _ _ _
  · cases d
    · cases b
      · exact Or.inr ⟨⟨true,rfl⟩,.inr (.inr rfl)⟩
      · exact Or.inr ⟨⟨true,rfl⟩,.inr (.inl rfl)⟩
    · exact Or.inl (.inr (.inr (.inr rfl)))
  · exact Or.inl (.inl rfl)

theorem one_shape :
    ((oneTree P a tag).upper 0 = true ∧ (oneTree P a tag).upper 1 = false) ∧
    (∀ x p o r, let e := (oneTree P a tag).next x p o r
      oneBatch e.2.1 e.2.2.2) ∧
    (∀ x b o r, let e := (oneTree P a tag).next x (resultOf b) o r
      (∃ b', e.2.1 = resultOf b') ∧ e.2.2.2 = []) := by
  refine ⟨⟨rfl,rfl⟩,?_,?_⟩
  · intro x p o r
    simp only [oneTree,stated,scanner]
    cases respond a o.1 r with
    | none => exact Or.inl (.inl rfl)
    | some s => exact scan_batch P a tag x s o.2 p
  intro x b o r
  simp only [oneTree,stated,scanner]
  cases respond a o.1 r
  · exact ⟨⟨true,rfl⟩,rfl⟩
  · exact ⟨⟨b,rfl⟩,rfl⟩

theorem one_direction (x : Option (Flags k)) (p : Phase Q k) (o : Pick k × Bool) (r : Bool) :
    ((oneTree P false tag).next x p o r).1 = r ∧
    ((oneTree P false tag).next x p o true).2.1 = resultOf true ∧
    ((oneTree P false tag).next x p o true).2.2.2 = [] := by
  cases r <;> exact ⟨rfl,rfl,rfl⟩

end Parity
