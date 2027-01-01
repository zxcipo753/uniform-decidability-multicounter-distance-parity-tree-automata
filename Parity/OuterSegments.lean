module
public import Parity.ArenaGame
public import Parity.Collapse

@[expose] public section
namespace Parity

variable {X A R : Type} {E : Arena X A R} {e N n K d a b : ℕ} {reg : X → ℕ}

-- Without counters, a continuing ordinary move is idle. Its dummy count
-- and the optional choices on the encompassing arena can be ignored.
theorem no_levels [Nonempty R] (bd : BoundedPriorities E d) (bare : BareEnds E)
    (idle : ∀ x u, E.offer x u → E.cmd u = .inner [] ∨ E.cmd u = .bare)
    (le : n ≤ N) (W : ℕ) : Follow E N n (copies 0 W d) := by
  apply one_level_no_reset bd _ bare _ le (Nat.succ_pos _)
  · intro x u h us eq
    rcases idle x u h with g|g <;> rw [g] at eq <;> cases eq
    rfl
  · intro x u _ _ h _
    rcases idle x u h with g|g <;> rw [g] <;> simp

def LowOdd (E : Arena X A R) (e : ℕ) :=
  ∀ x u v y, E.offer x u → E.dest x u v = some y →
    E.cmd u = .reset → E.mark x u v < e → E.mark x u v % 2 = 1

theorem erased_mark {U : Requirement X} {x y : X} {u : A} {v : R}
    (dst : (stop E e U).dest x u v = some y) (rs : E.cmd u = .reset) :
    E.mark x u v ≠ e := by
  intro eq
  simp [stop,resetMark,rs,eq] at dst

theorem smaller_register (h : Registered E e reg) (U : Requirement X) :
    Registered (stop E e U) (e-1) reg := by
  intro x u v y l dst
  have g := h _ _ _ _ l (stop_dest dst)
  change match resetMark E x u v with
    | some m => m = max (reg x) (E.priority x u v) ∧ m ≤ e-1 ∧ reg y = 0
    | none => reg y = max (reg x) (E.priority x u v)
  cases eq : E.cmd u <;> simp only [resetMark,eq] at g ⊢
  all_goals try exact g
  have ne := erased_mark dst eq
  exact ⟨g.1,by have := g.2.1; omega,g.2.2⟩

theorem stop_bounds (bd : BoundedPriorities E d) (single : SingleLevel E)
    (bare : BareEnds E) (e : ℕ) (U : Requirement X) :
    BoundedPriorities (stop E e U) d ∧ SingleLevel (stop E e U) ∧ BareEnds (stop E e U) :=
  ⟨fun _ _ _ _ l dst => bd _ _ _ _ l (stop_dest dst),single,
    fun _ _ _ _ l dst => bare _ _ _ _ l (stop_dest dst)⟩

theorem reset_bound {x y : X} {u : A} {v : R} (h : Registered E e reg)
    (l : E.offer x u) (dst : E.dest x u v = some y) (rs : E.cmd u = .reset) :
    E.mark x u v ≤ e := by
  have g := h _ _ _ _ l dst
  simp only [resetMark,rs] at g
  exact g.2.1

theorem only_odd_response [Nonempty R] (bd : BoundedPriorities E d)
    (single : SingleLevel E) (bare : BareEnds E) (h : Registered E e reg)
    (odd : LowOdd E (e+1)) (le : n ≤ N) (pos : 0 < K) : Follow E N n K := by
  induction e generalizing E with
  | zero =>
    apply one_level_no_reset bd single bare _ le pos
    intro x u v y l dst rs
    have bound := reset_bound h l dst rs
    have := odd x u v y l dst rs (by omega)
    omega
  | succ e ih =>
    by_cases parity : (e+1)%2 = 1
    · apply odd_response pos (register_odd h parity)
      obtain ⟨b',s',t'⟩ := stop_bounds bd single bare (e+1) (restartTest E N (e+1))
      exact ih b' s' t' (smaller_register h _) (fun x u v y l dst rs lt =>
        odd x u v y l (stop_dest dst) rs (lt.trans (Nat.lt_succ_self _)))
    · have bound : ∀ x u v y, E.offer x u → E.dest x u v = some y → E.cmd u = .reset →
          E.mark x u v ≤ e := by
        intro x u v y l dst rs
        have r := reset_bound h l dst rs
        have := odd x u v y l dst rs (by omega)
        by_contra bad
        have eq : E.mark x u v = e+1 := by omega
        exact parity (eq ▸ this)
      apply ih bd single bare _ (fun x u v y l dst rs lt =>
        odd x u v y l dst rs (lt.trans (Nat.lt_succ_self _)))
      intro x u v y l dst
      have g := h x u v y l dst
      cases eq : E.cmd u <;> simp only [resetMark,eq] at g ⊢
      all_goals try exact g
      exact ⟨g.1,bound _ _ _ _ l dst eq,g.2.2⟩

-- No response graph is assumed here. This includes the first distinguished
-- mark and permits repeated lower resets of arbitrary odd marks.
theorem single_segment [Nonempty R] (bd : BoundedPriorities E d)
    (single : SingleLevel E) (bare : BareEnds E) (h : Registered E e reg)
    (odd : LowOdd E e) (room : a+b+1 ≤ N) (le : n ≤ b) (pos : 0 < K)
    (s : Bool) (θ : Rank) :
    SegmentGraph E n K e (fun x => Under E N e s θ x a)
      (guarantees E N e s θ (a+b+1)) := by
  apply segment room
  intro U
  obtain ⟨b',s',t'⟩ := stop_bounds bd single bare e U
  apply only_odd_response b' s' t' (smaller_register h U) _ le pos
  intro x u v y l dst rs _
  have bound := reset_bound h l (stop_dest dst) rs
  exact odd _ _ _ _ l (stop_dest dst) rs (lt_of_le_of_ne bound (erased_mark dst rs))

end Parity
