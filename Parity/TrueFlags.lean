module
public import Parity.ScanStep

@[expose] public section
namespace Parity
set_option maxHeartbeats 1800000
variable {Q : Type} {k : ℕ}

def zeroBits (P : Program Q k) (m : ℕ) : Flags k :=
  fun r => decide ((computation P m).2 r = 0)

def totalsOK (P : Program Q k) (m : ℕ) (i j : Values k) :=
  Live P m ∧ ∀ r, i r ≤ m ∧ i r = j r + (computation P m).2 r

theorem totals_initial (P : Program Q k) : totalsOK P 0 0 0 :=
  ⟨fun _ h => (Nat.not_lt_zero _ h).elim,fun _ => ⟨le_rfl,rfl⟩⟩

variable {P : Program Q k} {m n : ℕ} {i j : Values k}

theorem totals_next (ok : totalsOK P m i j) {q : Q} {u : Fin k → Fin 3}
    (op : instruction P (computation P m) = some (q,u)) :
    (computation P (m+1)).1 = q ∧
      totalsOK P (m+1) (countOp i u 1) (countOp j u 2) := by
  refine ⟨by simp [computation,advanceRecord,op],?_,?_⟩
  · intro r l
    rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl|lt
    · rw [op]; simp
    exact ok.1 _ lt
  intro r
  obtain ⟨le,eq⟩ := ok.2 r
  have nz : u r = 2 → (computation P m).2 r ≠ 0 :=
    fun e => of_decide_eq_false (P.safe _ _ _ _ op r e)
  simp only [computation,advanceRecord,op,beforeBlock,countOp]
  split_ifs <;> omega

theorem valid_flag_test (ok : totalsOK P m i j) (z : Flags k) (cap : m ≤ n) (a : Bool) :
    flagTest a n i j z ↔ if a then z = zeroBits P m else z ≠ zeroBits P m := by
  have ev (r : Fin k) (b : Bool) :
      afford i j n r b ↔ b = zeroBits P m r := by
    obtain ⟨le,eq⟩ := ok.2 r
    cases b <;> simp [afford,pad_iff,zeroBits] <;> omega
  cases a <;> simp only [flagTest,quantifyScan,ev,seeFlag,↓reduceIte,
    Bool.false_eq_true,ne_eq,funext_iff]
  · push Not
    apply exists_congr
    intro r
    cases z r <;> cases zeroBits P m r <;> decide

theorem true_flags (ok : totalsOK P m i j) (z : Flags k)
    (h : flagTest true n i j z) : z = zeroBits P m := by
  funext r
  have v : afford i j n r (z r) := h r
  have := (ok.2 r).2
  unfold zeroBits
  cases e : z r <;> simp [afford,pad_iff,e] at v ⊢ <;> omega

theorem no_false_alarm (ok : totalsOK P m i j) (n : ℕ) :
    ¬ flagTest false n i j (zeroBits P m) := by
  rintro ⟨r,h⟩
  have := (ok.2 r).2
  by_cases eq : (computation P m).2 r = 0 <;>
    simp [seeFlag,zeroBits,eq,afford,pad_iff] at h <;> omega

end Parity
