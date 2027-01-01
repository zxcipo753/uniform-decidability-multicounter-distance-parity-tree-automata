module
public import Parity.TracePrice

@[expose] public section
namespace Parity
set_option maxHeartbeats 1600000
variable {Q : Type} {k : ℕ} {P : Program Q k} {n m : ℕ} {i j : Values k}

theorem flag_raise {z : Flags k} (h : flagTest false n i j z) (l : n ≤ m) :
    flagTest false m i j z := by
  obtain ⟨r,v⟩ := h
  refine ⟨r,?_⟩
  simp only [afford,pad_iff] at v ⊢
  split_ifs at * <;> omega

theorem error_rises (tag : Bool) (t : Tape k) (q : Q) (c : ℕ)
    (l : n ≤ m) (h : checksAt P false tag n t q c i j) :
    checksAt P false tag m t q c i j := by
  by_cases e : ∃ d, markAt t d
  · obtain ⟨d,hd⟩ := e
    induction d generalizing t q c i j with
    | zero =>
      rw [stop_scan _ _ _ _ _ _ _ _ _ hd] at h ⊢
      exact ⟨h.1.trans l,rfl⟩
    | succ d ih =>
      cases e : t [] with
      | none =>
        rw [stop_scan _ _ _ _ _ _ _ _ _ e] at h ⊢
        exact ⟨h.1.trans l,rfl⟩
      | some z =>
        rw [checks_step _ _ _ _ _ _ _ _ _ _ e] at h ⊢
        rcases h with u|v
        · apply Or.inl
          unfold afterChecks at *
          cases op : P.next q z with
          | none => exact rfl
          | some w =>
            rw [op] at u
            exact ih _ _ _ u hd
        exact Or.inr (flag_raise v l)
  exact (no_end P false tag m t (not_exists.mp e) q c i j).mpr rfl

theorem time_price (P : Program Q k) (tag : Bool) (t : Tape k) (q : Q) (m d : ℕ)
    (i j : Values k) (h : markAt t d) :
    checksAt P false tag (m+d) t q m i j := by
  induction d generalizing t q m i j with
  | zero => exact (stop_scan _ _ _ _ _ _ _ _ _ h).mpr ⟨le_rfl,rfl⟩
  | succ d ih =>
    cases e : t [] with
    | none => exact (stop_scan _ _ _ _ _ _ _ _ _ e).mpr ⟨by omega,rfl⟩
    | some z =>
      rw [checks_step _ _ _ _ _ _ _ _ _ _ e]
      apply Or.inl
      unfold afterChecks
      split
      · rfl
      rw [show m+(d+1) = m+1+d by omega]
      exact ih _ _ _ _ _ h

theorem halt_price (tag : Bool) (t : Tape k) (halt : instruction P (computation P n) = none)
    (ok : totalsOK P m i j) (le : m ≤ n) :
    checksAt P false tag n t (computation P m).1 m i j := by
  generalize hd : n - m = d
  induction d generalizing m i j t with
  | zero =>
    have : m = n := by omega
    subst m
    cases e : t [] with
    | none => exact (stop_scan _ _ _ _ _ _ _ _ _ e).mpr ⟨le_rfl,rfl⟩
    | some z =>
      rw [checks_step _ _ _ _ _ _ _ _ _ _ e]
      by_cases eq : z = zeroBits P n
      · subst z
        apply Or.inl
        change P.next (computation P n).1 (zeroBits P n) = none at halt
        rw [afterChecks,halt]
      exact Or.inr ((valid_flag_test ok z le_rfl false).mpr eq)
  | succ d ih =>
    cases e : t [] with
    | none => exact (stop_scan _ _ _ _ _ _ _ _ _ e).mpr ⟨by omega,rfl⟩
    | some z =>
      by_cases eq : z = zeroBits P m
      · subst z
        cases op : instruction P (computation P m) with
        | none =>
          rw [checks_step _ _ _ _ _ _ _ _ _ _ e]
          apply Or.inl
          change P.next (computation P m).1 (zeroBits P m) = none at op
          rw [afterChecks,op]
        | some w =>
          rw [true_step false tag t n e ok op]
          exact Or.inl (ih _ (totals_next ok op).2 (by omega) (by omega))
      rw [checks_step _ _ _ _ _ _ _ _ _ _ e]
      exact Or.inr ((valid_flag_test ok z (show m ≤ n by omega) false).mpr eq)

end Parity
