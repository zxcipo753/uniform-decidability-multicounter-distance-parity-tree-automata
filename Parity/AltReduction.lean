module
public import Parity.TracePrice

@[expose] public section
namespace Parity
set_option maxHeartbeats 1400000

variable {Q : Type} {k : ℕ} (P : Program Q k)

theorem event_cylinder (t : Tape k) (n : ℕ)
    (w : mixedLevel (oneTree P true false) t n) :
    ∃ v, EventAt P v ∧ ∀ m, mixedLevel (oneTree P true false) t m ↔ v ≤ m := by
  have eq m : mixedLevel (oneTree P true false) t m ↔ checksAt P true false m
      (descend t false) (computation P 0).1 0 0 0 := by
    rw [begin_scan,and_iff_right (Or.inl rfl)]; rfl
  have h := (eq n).mp w
  by_cases e : ∃ d, markAt (descend t false) d
  · obtain ⟨d,hd⟩ := e
    obtain ⟨v,_,event,hv⟩ := accepted_price _ d n hd (totals_initial P) h
    exact ⟨v,event,fun m => (eq m).trans (hv m)⟩
  exact ((Ne.symm Bool.false_ne_true) ((no_end P true false n _ (not_exists.mp e) _ _ _ _).mp h)).elim

theorem alternating_reduction :
    (∀ n t, mixedLevel (oneTree P true false) t n → mixedLevel (oneTree P true false) t (n+1)) ∧
    (∃ t, ∀ n, ¬ mixedLevel (oneTree P true false) t n) ∧
    ((∃ b, ∀ m ≥ b, ∀ t, mixedLevel (oneTree P true false) t m ↔
          mixedLevel (oneTree P true false) t b) ↔
      ∃ l, ∀ j, EventAt P j → j ≤ l) := by
  have inc (t : Tape k) (n m : ℕ) (le : n ≤ m) (w : mixedLevel (oneTree P true false) t n) :
      mixedLevel (oneTree P true false) t m := by
    obtain ⟨_,_,eq⟩ := event_cylinder P t n w
    exact (eq m).mpr (((eq n).mp w).trans le)
  refine ⟨fun n t => inc t n _ (Nat.le_succ n),?_,?_⟩
  · let t : Tape k := fun _ => some (fun _ => false)
    have h : noMark t := by
      intro d
      induction d with
      | zero => simp [t,markAt]
      | succ d ih => exact ih
    exact ⟨t,fun n w => (Ne.symm Bool.false_ne_true) ((no_end P true false n t h _ _ _ _).mp
      ((begin_scan ..).mp w).2)⟩
  constructor
  · rintro ⟨b,h⟩
    refine ⟨b,fun j e => ?_⟩
    have p := (prefix_price P true false (max j b) j e.1).mpr ⟨le_max_left _ _,e.2⟩
    exact ((prefix_price P true false b j e.1).mp ((h _ (le_max_right _ _) _).mp p)).1
  rintro ⟨b,h⟩
  refine ⟨b,fun m l t => ⟨fun w => ?_,inc t b m l⟩⟩
  obtain ⟨v,e,eq⟩ := event_cylinder P t m w
  exact (eq b).mpr (h v e)

end Parity
