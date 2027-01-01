module
public import Parity.RegisterMemory

@[expose] public section
namespace Parity
set_option maxHeartbeats 1600000
variable {k : ℕ}

def moveBlock (i : Fin k) (r : ℕ) := sendBlock i (fun a => decide (a = r))

theorem move_reg (i : Fin k) (r : ℕ) (s : Bank) (ne : i.val ≠ r) (zero : s r = 0) :
    realizesReg (moveBlock i r) s (writeCell (writeCell s i.val 0) r (s i.val)) := by
  have eq : spread s i.val (fun a => decide (a = r)) (s i.val) =
      writeCell (writeCell s i.val 0) r (s i.val) := by
    funext j
    by_cases h : j = i.val
    · subst j; simp [writeCell,spread,ne]
    by_cases e : j = r
    · subst j; simp [writeCell,spread,h,zero]
    simp [writeCell,spread,e,h]
  rw [← eq]; exact send_regs i _ _

def dupBlock (i d : Fin k) (r : ℕ) := seqBlock
  (sendBlock i (fun a => decide (a = r ∨ a = d.val))) (moveBlock d i.val)

theorem dup_reg (i d : Fin k) (r : ℕ) (s : Bank) (h : i.val < r) (e : r < d.val)
    (zr : s r = 0) (zd : s d.val = 0) :
    realizesReg (dupBlock i d r) s (writeCell s r (s i.val)) := by
  let C := fun j => decide (j = r ∨ j = d.val)
  let t := spread s i.val C (s i.val)
  have ti : t i.val = 0 := by simp [t,spread]
  have td : t d.val = s i.val := by
    simp [t,spread,C,show d.val ≠ i.val by omega,zd]
  have eq : writeCell (writeCell t d.val 0) i.val (t d.val) = writeCell s r (s i.val) := by
    rw [td]
    funext j
    by_cases p : j = i.val
    · subst j; simp [writeCell,h.ne]
    by_cases q : j = d.val
    · subst j; simp [writeCell,p,zd,e.ne']
    by_cases z : j = r
    · subst j; simp [writeCell,p,q,t,spread,C,zr]
    simp [writeCell,t,spread,C,p,q,z]
  rw [← eq]
  exact reg_seq (send_regs i C s) (move_reg d i.val t (by omega) ti)

def wipeRange (k d : ℕ) : ℕ → RegBlock k
  | 0 => singleBlock 0
  | m+1 => if h : d+m < k then seqBlock (wipeRange k d m) (wipeBlock ⟨d+m,h⟩)
      else singleBlock 0

def erased (s : Bank) (d n : ℕ) : Bank :=
  fun r => if d ≤ r ∧ r < d+n then 0 else s r

theorem wipe_range (k d n : ℕ) (s : Bank) (le : d+n ≤ k) :
    realizesReg (wipeRange k d n) s (erased s d n) := by
  induction n with
  | zero =>
    have eq : erased s d 0 = s := by
      funext r; unfold erased; split <;> first | rfl | omega
    rw [eq]; exact reg_idle _ _
  | succ n ih =>
    have eq : erased s d (n+1) = writeCell (erased s d n) (d+n) 0 := by
      funext r; simp only [erased,writeCell]; split_ifs <;> first | rfl | omega
    rw [eq,wipeRange,dite_eq_left (show d+n < k by omega)]
    exact reg_seq (ih (by omega)) (wipe_cell _ _)

end Parity
