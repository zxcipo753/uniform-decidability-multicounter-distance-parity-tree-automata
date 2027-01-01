module
public import Parity.RegisterBlock

@[expose] public section
namespace Parity
set_option maxHeartbeats 1800000

abbrev Bank := ℕ → ℕ
def viewBank (k : ℕ) (s : Bank) : Values k := fun r => s r.val
def writeCell (s : Bank) (i v : ℕ) : Bank := fun j => if j = i then v else s j
def clearFrom (s : Bank) (i : ℕ) := ∀ j ≥ i, s j = 0
def realizesReg {k : ℕ} (G : RegBlock k) (s t : Bank) :=
  takesBlock G (viewBank k s) (viewBank k t)

variable {k r : ℕ}

theorem reg_seq {A B : RegBlock k} {s t w : Bank} (h : realizesReg A s t) (g : realizesReg B t w) :
    realizesReg (seqBlock A B) s w := seq_run h g

theorem reg_idle (k : ℕ) (s : Bank) : realizesReg (singleBlock (0 : OpRow k)) s s := by
  have h := single_run 0 (viewBank k s)
  rw [idle_regs] at h
  exact h

def cellBlock (r : ℕ) (d : Fin 3) : RegBlock k :=
  singleBlock (fun i => if i.val = r then d else 0)

theorem cell_run (s : Bank) (r : ℕ) (d : Fin 3) :
    realizesReg (cellBlock (k := k) r d) s
      (writeCell s r (s r + (if d = 1 then 1 else 0) - (if d = 2 then 1 else 0))) := by
  unfold cellBlock realizesReg
  have e := single_run (fun i : Fin k => if i.val = r then d else 0) (viewBank k s)
  convert e using 1
  funext i
  by_cases a : i.val = r <;> simp [viewBank,writeCell,changeRegs,a]

theorem cell_inc (s : Bank) (r : ℕ) :
    realizesReg (cellBlock (k := k) r 1) s (writeCell s r (s r+1)) := by
  simpa using cell_run (k := k) s r 1

theorem cell_dec (s : Bank) (r : ℕ) :
    realizesReg (cellBlock (k := k) r 2) s (writeCell s r (s r-1)) := by
  simpa using cell_run (k := k) s r 2

theorem repeat_bank (i : Fin k) {G : RegBlock k} (s : ℕ → Bank) (m : ℕ)
    (steps : ∀ j < m, s j i.val ≠ 0 ∧ realizesReg G (s j) (s (j+1)))
    (last : s m i.val = 0) : realizesReg (repeatBlock i G) (s 0) (s m) := by
  induction m generalizing s with
  | zero => exact repeat_done i G _ last
  | succ m ih =>
    obtain ⟨h,g⟩ := steps 0 (by omega)
    exact repeat_again i (v := viewBank k (s 0)) h g
      (ih (fun n => s (n+1)) (fun j l => steps _ (by omega)) last)

def wipeBlock (r : Fin k) := repeatBlock r (cellBlock r.val 2)

theorem wipe_cell (r : Fin k) (s : Bank) :
    realizesReg (wipeBlock r) s (writeCell s r.val 0) := by
  let a := fun m => writeCell s r.val (s r.val - m)
  have initial : a 0 = s := by funext i; by_cases e : i = r.val <;> simp [a,writeCell,e]
  have stop : a (s r.val) = writeCell s r.val 0 := by simp [a]
  have steps (j) (l : j < s r.val) :
      a j r.val ≠ 0 ∧ realizesReg (cellBlock (k := k) r.val 2) (a j) (a (j+1)) := by
    refine ⟨by simp [a,writeCell]; omega,?_⟩
    have eq : writeCell (a j) r.val (a j r.val - 1) = a (j+1) := by
      funext i
      by_cases e : i = r.val <;> simp [a,writeCell,e]
      omega
    rw [← eq]; exact cell_dec _ _
  have h := repeat_bank r a _ steps (by simp [a,writeCell])
  rw [initial,stop] at h
  exact h

-- A transfer empties one register and can increment several others at once.
def sendBlock (r : Fin k) (D : ℕ → Bool) := repeatBlock r
  (singleBlock (fun i => if i.val = r.val then 2 else if D i.val then 1 else 0))

def spread (s : Bank) (r : ℕ) (D : ℕ → Bool) (m : ℕ) : Bank :=
  fun i => if i = r then s r - m else if D i then s i + m else s i

theorem send_regs (r : Fin k) (D : ℕ → Bool) (s : Bank) :
    realizesReg (sendBlock r D) s (spread s r.val D (s r.val)) := by
  let a := spread s r.val D
  have initial : a 0 = s := by
    funext i; by_cases e : i = r.val <;> simp [a,spread,e]
  let u : OpRow k := fun i => if i.val = r.val then 2 else if D i.val then 1 else 0
  have steps (j) (l : j < s r.val) :
      a j r.val ≠ 0 ∧ realizesReg (singleBlock u) (a j) (a (j+1)) := by
    refine ⟨by simp [a,spread]; omega,?_⟩
    have eq : changeRegs (viewBank k (a j)) u = viewBank k (a (j+1)) := by
      funext i
      by_cases e : i.val = r.val <;> cases f : D i.val <;>
        simp [changeRegs,viewBank,a,u,spread,e,f] <;> omega
    unfold realizesReg
    rw [← eq]
    exact single_run _ _
  have h := repeat_bank r a _ steps (by simp [a,spread])
  rw [initial] at h
  exact h

end Parity
