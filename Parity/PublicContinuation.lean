module
public import Parity.RoundSummary

@[expose] public section
namespace Parity
variable {Q C : Type} {r m a : ℕ}
    [DecidableEq (Letter Q C r)] {L : ClassList (Letter Q C r) m}
    {v : ℕ → ChoiceRow (Letter Q C r) m}
    {P : ℕ → Buffers (Letter Q C r)} {U : ℕ → ℕ → Block (Letter Q C r)}

theorem prefix_records (h : Records P U v)
    (ok : ∀ t < a, rowLegal L (deviceAt v t) (v t)) :
    LegalPrefix L P U (depthAt v) a := by
  have eq : ∀ t (i : Fin m), addTo (deviceAt v t) (v t) i =
      testsFor (summaries (P t i.val ++ [U t i.val])) := by
    intro t i
    simp only [addTo,matching_device h,snapshotAt,append_tests,summaries,List.map_append,
      List.map_cons,List.map_nil,h.2]
  refine ⟨h.1.1,fun t l => ⟨h.1.2 t,?_,?_⟩⟩
  · intro i lt
    have le : i+1 < m := lt_of_le_of_lt lt (v t).1.isLt
    have g := (ok t l).1 ⟨i,by omega⟩ ⟨i+1,le⟩ rfl lt
    rw [eq,← h.2] at g
    exact g
  have g := (ok t l).2
  rw [eq] at g
  exact g

-- The continuation leaves every displayed row unchanged before a.
-- The completed prefix need never agree with the long-factor policy.
theorem public_continuation [Fintype Q] [Fintype C]
    (ok : ∀ t < a, rowLegal L (deviceAt v t) (v t)) :
    ∃ F : (ℕ → Letter Q C r) → ℕ → ChoiceRow (Letter Q C r) m,
      (∀ w t, t < a → F w t = v t) ∧
      (∀ w u t, (∀ i ≤ t, a ≤ i → w i = u i) → F w t = F u t) ∧
      ∀ w, (∀ t ≥ a, ∀ j : Fin m, j.val = 0 → (F w t).2 j = w t) ∧
        validRows L (F w) ∧ StageFair (depthAt (F w)) (stableNumber L) m := by
  obtain ⟨B,V,h,_⟩ := restore v (fun _ => 1)
  have prior := prefix_records h ok
  let F := fun w t => if t < a then v t else resumeRow L (resumed L B a w t) (w t)
  refine ⟨F,fun _ _ l => ite_eq_left l,?_,?_⟩
  · intro w u t same
    by_cases l : t < a
    · simp only [F,ite_eq_left l]
    simp only [F,ite_eq_right l]
    exact resume_causal _ _ _ same (by omega)
  intro w
  let Y := resumed L B a w
  let D := fun t => if t < a then depthAt v t else stopIndex L 3 (Y t) (w t)
  let W := fun t => if t < a then V t else arrivals L 3 (Y t) (w t)
  obtain ⟨_,later,legal,fair⟩ := resume_any_prefix prior w
  have e : depthAt (F w) = D := by
    funext i
    by_cases l : i < a
    · simp only [depthAt,F,D,ite_eq_left l]
    simp only [depthAt,F,D,ite_eq_right l]; rfl
  have data : Records Y W (F w) := by
    refine ⟨by rw [e]; exact legal.1,?_⟩
    intro t i
    by_cases lt : t < a
    · simp only [F,W,ite_eq_left lt,h.2]
    simp only [F,W,ite_eq_right lt]; rfl
  refine ⟨?_,(row_exact data).mpr (by rw [e]; exact legal),by rw [e]; exact fair⟩
  intro t ge j z
  rw [← data.2 t j,z,show W t 0 = (w t,[w t]) from (later t ge).1]

end Parity
