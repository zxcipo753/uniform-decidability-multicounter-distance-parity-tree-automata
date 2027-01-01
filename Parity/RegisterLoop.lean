module
public import Parity.RegisterCompose

@[expose] public section
namespace Parity
set_option maxHeartbeats 1800000
variable {n k : ℕ} {d : ℕ} {s : Bank}

def loopBase (s : Bank) (d N j : ℕ) :=
  writeCell (writeCell s d (N-j)) (d+1) j

def loopBank (s : Bank) (d N j v : ℕ) := writeCell (loopBase s d N j) (d+2) v

theorem loop_zero (z : clearFrom s d) (N : ℕ) :
    loopBase s d N 0 = writeCell s d N := by
  funext r
  by_cases e : r = d+1
  · subst r; simp [loopBase,writeCell,z (d+1) (by omega)]
  simp [loopBase,writeCell,e]

theorem loop_input (N j v : ℕ) (r : ℕ) (h : r < d) :
    loopBank s d N j v r = s r := by
  simp [loopBank,loopBase,writeCell,h.ne,show r ≠ d+1 by omega,show r ≠ d+2 by omega]

theorem loop_low (z : clearFrom s d) (N j : ℕ) : clearFrom (loopBase s d N j) (d+2) := by
  intro i h
  simp [loopBase,writeCell,show i ≠ d by omega,show i ≠ d+1 by omega,z i (by omega)]

theorem loop_high (z : clearFrom s d) (N j v : ℕ) : clearFrom (loopBank s d N j v) (d+3) := by
  intro i h
  simp [loopBank,writeCell,show i ≠ d+2 by omega,loop_low z N j i (by omega)]

theorem loop_acc (z : clearFrom s d) (N j v w : ℕ) (bound : d+3 < k) :
    realizesReg (returnBlock (d+2) (⟨d+3,bound⟩ : Fin k))
      (writeCell (loopBank s d N j v) (d+3) w) (loopBank s d N j w) := by
  refine return_reg (d := d+2) (s := loopBase s d N j) _ _ (Nat.lt_succ_self _)
    (fun r h => ?_) (loop_low z _ _) (loop_high z _ _ _)
  simp [loopBank,writeCell,h.ne]

theorem loop_tick (s : Bank) (d N j v : ℕ) :
    realizesReg (seqBlock (cellBlock (k := k) d 2) (cellBlock (d+1) 1))
      (loopBank s d N j v) (loopBank s d N (j+1) v) := by
  let t := loopBank s d N j v
  let u := writeCell t d (t d - 1)
  have eq : writeCell u (d+1) (u (d+1)+1) = loopBank s d N (j+1) v := by
    funext i
    simp only [u,t,loopBank,loopBase,writeCell]
    split_ifs <;> first | rfl | omega
  rw [← eq]
  exact reg_seq (cell_dec t d) (cell_inc u (d+1))

def loopSources (d : ℕ) (p : Fin n → ℕ) : Fin (n+2) → ℕ :=
  Fin.cons (d+1) (Fin.cons (d+2) p)

theorem loop_sources {p : Fin n → ℕ} (h : ∀ i, p i < d) (N j v : ℕ) :
    readArgs (loopBank s d N j v) (loopSources d p) =
      List.Vector.cons j (List.Vector.cons v (readArgs s p)) := by
  apply List.Vector.ext
  intro i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [readArgs,loopSources,loopBank,loopBase,writeCell]
  refine Fin.cases ?_ (fun r => ?_) i
  · simp [readArgs,loopSources,loopBank,writeCell]
    rfl
  simp [readArgs,loopSources,loop_input N j v _ (h r)]

end Parity
