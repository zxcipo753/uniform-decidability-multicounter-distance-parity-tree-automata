module
public import Parity.ScanNoEnd
public import Parity.TrueFlags

@[expose] public section
namespace Parity
set_option maxHeartbeats 1800000
variable {Q : Type} {k : ℕ} {P : Program Q k} {i j : Values k} {m : ℕ}

theorem true_step (a tag : Bool) (t : Tape k) (n : ℕ)
    (e : t [] = some (zeroBits P m)) (ok : totalsOK P m i j)
    {q : Q} {u : Fin k → Fin 3} (op : instruction P (computation P m) = some (q,u)) :
    checksAt P a tag n t (computation P m).1 m i j ↔
      together a (checksAt P a tag n (descend t false) (computation P (m+1)).1
        (m+1) (countOp i u 1) (countOp j u 2)) (flagTest a n i j (zeroBits P m)) := by
  change P.next (computation P m).1 (zeroBits P m) = _ at op
  rw [checks_step _ _ _ _ _ _ _ _ _ _ e,(totals_next ok op).1,afterChecks,op]

def traceTape (P : Program Q k) (m d : ℕ) : Tape k :=
  fun l => if l.length < d then some (zeroBits P (m+l.length)) else none

def wrapTape (t : Tape k) : Tape k := fun l => if l.isEmpty then none else t l.dropLast

theorem wrap_tail (t : Tape k) : descend (wrapTape t) false = t := by
  funext l
  simp [descend,wrapTape]

theorem trace_price (a tag : Bool) (n d : ℕ) (ok : totalsOK P m i j)
    (live : Live P (m+d)) :
    checksAt P a tag n (traceTape P m d) (computation P m).1 m i j ↔
      m+d ≤ n ∧ (!a || P.event (computation P (m+d)).1) = true := by
  induction d generalizing m i j with
  | zero => exact stop_scan _ _ _ _ _ _ _ _ _ rfl
  | succ d ih =>
    have e : traceTape P m (d+1) [] = some (zeroBits P m) := rfl
    have tail : descend (traceTape P m (d+1)) false = traceTape P (m+1) d := by
      funext l
      simp [traceTape,descend,show m+(l.length+1)=m+1+l.length by omega]
    obtain ⟨⟨q,u⟩,op⟩ := Option.ne_none_iff_exists'.mp (live m (by omega))
    rw [true_step a tag _ n e ok op,tail]
    rw [show m+(d+1) = m+1+d by omega] at live ⊢
    rw [ih (totals_next ok op).2 live]
    cases a
    · exact or_iff_left (no_false_alarm ok n)
    · refine ⟨And.left,fun h => ⟨h,?_⟩⟩
      exact (valid_flag_test ok _ ((show m ≤ m+1+d by omega).trans h.1) true).mpr rfl

theorem prefix_price (P : Program Q k) (a tag : Bool) (n d : ℕ) (live : Live P d) :
    mixedLevel (oneTree P a tag) (wrapTape (traceTape P 0 d)) n ↔
      d ≤ n ∧ (!a || P.event (computation P d).1) = true := by
  rw [begin_scan,wrap_tail,and_iff_right (Or.inr (by rfl))]
  simpa only [Nat.zero_add,computation] using
    (trace_price a tag n d (totals_initial P) (by simpa using live))

theorem accepted_price (t : Tape k) (d n : ℕ) (h : markAt t d) (ok : totalsOK P m i j)
    (w : checksAt P true false n t (computation P m).1 m i j) :
    ∃ v, m ≤ v ∧ EventAt P v ∧
      ∀ l, checksAt P true false l t (computation P m).1 m i j ↔ v ≤ l := by
  induction d generalizing t m i j with
  | zero =>
    have eq l := stop_scan P true false l t (computation P m).1 m i j h
    have event : P.event (computation P m).1 = true := ((eq n).mp w).2
    refine ⟨m,le_rfl,⟨ok.1,event⟩,fun l => ?_⟩
    simp [eq,event]
  | succ d ih =>
    cases e : t [] with
    | none =>
      have eq l := stop_scan P true false l t (computation P m).1 m i j e
      have event : P.event (computation P m).1 = true := ((eq n).mp w).2
      refine ⟨m,le_rfl,⟨ok.1,event⟩,fun l => ?_⟩
      simp [eq,event]
    | some z =>
      have step := (checks_step _ _ _ _ _ _ _ _ _ _ e).mp w
      have correct : z = zeroBits P m := true_flags ok z step.2
      subst z
      have op : instruction P (computation P m) ≠ none := by
        intro halt
        change P.next (computation P m).1 (zeroBits P m) = none at halt
        have c := step.1
        simp [afterChecks,halt] at c
      obtain ⟨⟨q,u⟩,op⟩ := Option.ne_none_iff_exists'.mp op
      have eq l := true_step true false t l e ok op
      obtain ⟨v,le,event,price⟩ :=
        ih (descend t false) h (totals_next ok op).2 (((eq n).mp w).1)
      refine ⟨v,by omega,event,fun l => ?_⟩
      rw [eq,price]
      exact ⟨And.left,fun hv => ⟨hv,(valid_flag_test ok _ (show m ≤ l by omega) true).mpr rfl⟩⟩

end Parity
