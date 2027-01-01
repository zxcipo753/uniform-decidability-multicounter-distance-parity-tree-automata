module
public import Parity.RegisterRecursion

@[expose] public section
namespace Parity
set_option maxHeartbeats 1800000

variable {k : ℕ}

def guardRow (z : Fin k → Bool) (u : OpRow k) (r : Fin k) :=
  if z r = true ∧ u r = 2 then (0 : Fin 3) else u r

theorem guard_change (v : Values k) (u : OpRow k) :
    changeRegs v (guardRow (emptyBits v) u) = changeRegs v u := by
  funext r
  unfold changeRegs guardRow emptyBits
  by_cases b : v r = 0 ∧ u r = 2
  · simp [b.1,b.2]
  simp [b]

def testBlock (G : RegBlock k) (i : Fin k) : Program (Option G.Ctrl ⊕ Bool) k :=
  ⟨.inl (some G.entry),Sum.elim (fun _ => false) id,fun q z =>
    match q with
    | .inr _ => none
    | .inl none => some (.inr (!z i),guardRow z (shiftReg i 2))
    | .inl (some p) => some (.inl (G.run p z).1,guardRow z (G.run p z).2),by
    rintro (o|b) z q' u eq r e
    · cases o <;> cases eq <;> unfold guardRow at e <;> split at e
      all_goals first | contradiction | (cases h : z r <;> simp_all)
    · contradiction⟩

theorem block_answers (G : RegBlock k) (i : Fin k)
    {q : Option G.Ctrl} {v w : Values k} (h : BlockRun G q v w)
    (b : Bool) (s : Values k) (e : (!emptyBits w i) = b) (out : changeRegs w (shiftReg i 2) = s) :
    Answers (testBlock G i) s b (Sum.inl q,v) := by
  induction h with
  | done w =>
    apply Answers.step
    · simp [instruction,testBlock]
    have f : advanceRecord (testBlock G i) (.inl none,w) = (.inr b,s) := by
      change (Sum.inr (!emptyBits w i),changeRegs w (guardRow (emptyBits w) (shiftReg i 2))) = _
      rw [guard_change,e,out]
    rw [f]
    exact Answers.done _ rfl rfl
  | @more q v p u w eq _ ih =>
    apply Answers.step
    · simp [instruction,testBlock]
    have f : advanceRecord (testBlock G i) (.inl (some q),v) =
        (.inl p,changeRegs v u) := by
      change (Sum.inl (G.run q (emptyBits v)).1,
        changeRegs v (guardRow (emptyBits v) (G.run q (emptyBits v)).2)) = _
      rw [guard_change,eq]
    rw [f]; exact ih e out

def fillCell (r : ℕ) : ℕ → RegBlock k
  | 0 => singleBlock 0
  | n+1 => seqBlock (fillCell r n) (cellBlock r 1)

theorem fill_cell (s : Bank) (r n : ℕ) (empty : s r = 0) :
    realizesReg (fillCell (k := k) r n) s (writeCell s r n) := by
  induction n with
  | zero =>
    have e : writeCell s r 0 = s := by
      funext i; by_cases b : i = r <;> simp [writeCell,b,empty]
    rw [e]; exact reg_idle k s
  | succ n ih =>
    have eq : writeCell (writeCell s r n) r (writeCell s r n r + 1) = writeCell s r (n+1) := by
      funext j; by_cases b : j = r <;> simp [writeCell,b]
    rw [← eq]; exact reg_seq ih (cell_inc _ _)

end Parity
