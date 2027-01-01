module
public import Parity.EventCode

@[expose] public section
namespace Parity

variable {Q : Type} {k i j : ℕ}

theorem event_injection (P : Program Q k) (ev : EventAt P i) (lt : i < j) :
    eventCount P i < eventCount P j := by
  have mono : Monotone (eventCount P) :=
    monotone_nat_of_le_succ fun a => by rw [eventCount]; omega
  have h := mono (show i+1 ≤ j from lt)
  rw [eventCount,ev.2] at h
  exact h

theorem bounded_indices (P : Program Q k) :
    (∃ b, ∀ i, EventAt P i → eventCount P i ≤ b) ↔
    ∃ l, ∀ i, EventAt P i → i ≤ l := by
  constructor
  · rintro ⟨b,h⟩
    obtain ⟨l,all⟩ := uniform_time (fun a : Fin (b+1) => fun n =>
        ∀ i, EventAt P i → eventCount P i = a.val → i ≤ n) (by
      intro a
      by_cases yes : ∃ i, EventAt P i ∧ eventCount P i = a.val
      · obtain ⟨i,ev,eq⟩ := yes
        refine ⟨i,fun n le j _ ej => ?_⟩
        by_contra bad
        have := event_injection P ev (show i < j by omega)
        omega
      exact ⟨0,fun _ _ i ev eq => (yes ⟨i,ev,eq⟩).elim⟩)
    exact ⟨l,fun i ev => all l le_rfl ⟨_,Nat.lt_succ_of_le (h i ev)⟩ i ev rfl⟩
  rintro ⟨l,h⟩
  have mono : Monotone (eventCount P) :=
    monotone_nat_of_le_succ fun a => by rw [eventCount]; omega
  exact ⟨eventCount P l,fun i ev => mono (h i ev)⟩

theorem length_codes (P : Program Q k) (x : ℕ) :
    (∃ n, LengthLevel (programWords P) x n) ↔ ∃ i, EventAt P i ∧ x = 2^eventCount P i := by
  constructor
  · rintro ⟨n,h⟩
    exact event_sound P x n h
  rintro ⟨i,ev,rfl⟩
  exact event_complete P ev

theorem coded_stabilization (P : Program Q k) :
    (∃ b, ∀ m ≥ b, ∀ x, LengthLevel (programWords P) x m ↔ LengthLevel (programWords P) x b) ↔
      ∃ l, ∀ i, EventAt P i → i ≤ l := by
  let E := fun j => ∃ i, EventAt P i ∧ eventCount P i = j
  have sound : ∀ x n, LengthLevel (programWords P) x n → ∃ j, x = 2^j ∧ E j := by
    intro x n a
    obtain ⟨i,h,e⟩ := event_sound P _ _ a
    exact ⟨_,e,i,h,rfl⟩
  have complete : ∀ j, E j → ∃ n, LengthLevel (programWords P) (2^j) n := by
    rintro _ ⟨i,h,rfl⟩
    exact event_complete P h
  rw [event_lengths _ E sound complete,← bounded_indices]
  refine exists_congr fun l => ⟨fun h i a => h _ ⟨i,a,rfl⟩,?_⟩
  rintro h _ ⟨i,a,rfl⟩
  exact h i a

end Parity
