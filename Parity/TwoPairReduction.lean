module
public import Parity.ProgramGraph

@[expose] public section
namespace Parity
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 65536

theorem header_unique {w : ℕ → Bool} {i j : ℕ} (a : header w i) (b : header w j) :
    i = j := by
  rcases lt_trichotomy i j with l|e|l
  · exact (Bool.false_ne_true ((b.1 i l).symm.trans a.2)).elim
  · exact e
  exact (Bool.false_ne_true ((a.1 j l).symm.trans b.2)).elim

def unaryInput (x : ℕ) : Tree Bool := fun h => decide (x ≤ h.length)

theorem unary_header (x : ℕ) : header (unaryInput x ∘ down) x := by
  refine ⟨fun j l => ?_,?_⟩
  · simp [unaryInput,down,Nat.not_le_of_lt l]
  simp [unaryInput,down]

variable {Q : Type} [DecidableEq Q] {k : ℕ}

theorem request_unary (P : Program Q k) (x n : ℕ) :
    mixedLevel (requestTree P) (unaryInput x) n ↔ LengthLevel (programWords P) x n := by
  rw [request_language]
  constructor
  · rintro ⟨i,h,ok⟩
    rwa [← header_unique h (unary_header x)]
  exact fun ok => ⟨_,unary_header x,ok⟩

theorem request_codes (P : Program Q k) (t : Tree Bool) :
    (∃ n, mixedLevel (requestTree P) t n) ↔
      ∃ i, EventAt P i ∧ header (t ∘ down) (2^eventCount P i) := by
  simp only [request_language]
  constructor
  · rintro ⟨n,x,h,p⟩
    obtain ⟨i,e,rfl⟩ := event_sound P x n p
    exact ⟨i,e,h⟩
  rintro ⟨i,e,h⟩
  obtain ⟨n,p⟩ := event_complete P e
  exact ⟨n,_,h,p⟩

theorem two_pair_reduction (P : Program Q k) :
    (∀ n t, mixedLevel (requestTree P) t n → mixedLevel (requestTree P) t (n+1)) ∧
    (∃ t, ∀ n, ¬ mixedLevel (requestTree P) t n) ∧
    ((∃ b, ∀ m ≥ b, ∀ t, mixedLevel (requestTree P) t m ↔ mixedLevel (requestTree P) t b) ↔
      ∃ l, ∀ j, EventAt P j → j ≤ l) := by
  refine ⟨?_,?_,?_⟩
  · intro n t
    simp only [request_language]
    rintro ⟨x,h,l,p,c⟩
    exact ⟨x,h,l,p,process_mono l c (Nat.le_succ _)⟩
  · refine ⟨fun _ => false,fun n h => ?_⟩
    obtain ⟨i,_,e⟩ := (request_codes P _).mp ⟨n,h⟩
    exact Bool.false_ne_true e.2
  rw [← coded_stabilization P]
  refine exists_congr fun b => forall_congr' fun m => forall_congr' fun _ => ?_
  constructor
  · intro h x
    simpa only [request_unary] using h (unaryInput x)
  intro h t
  simp only [request_language,h]

theorem request_shape (P : Program Q k) :
    ((requestTree P).upper 0 = true ∧ (requestTree P).upper 1 = false ∧
     (requestTree P).upper 2 = true ∧ (requestTree P).upper 3 = false) ∧
    (∀ a q o r, ((requestTree P).next a q o r).1 = r) ∧
    (∀ a q o, ((requestTree P).next a q o true).2.1 = none ∧
      ((requestTree P).next a q o true).2.2.2 = []) ∧
    (∀ a o r, (requestTree P).next a none o r = (r,none,0,[])) ∧
    (∀ a q o r, ((requestTree P).next a (some q) o r).2.2.1 = 1) := by
  refine ⟨⟨rfl,rfl,rfl,rfl⟩,?_,?_,fun _ _ _ => rfl,?_⟩
  · intro a q o r; cases q <;> cases r <;> rfl
  · intro a q o; cases q <;> exact ⟨rfl,rfl⟩
  intro a q o r; cases r <;> rfl

theorem request_matrix [Fintype Q] (P : Program Q k) :
    (∃ b, ∀ m, (decide (m < b) || mixedEqual (requestTree P) m b) = true) ↔
      ∃ l, ∀ j, EventAt P j → j ≤ l :=
  (mixed_stabilization (requestTree P)).symm.trans (two_pair_reduction P).2.2

end Parity
