module
public import Parity.BlockTest

@[expose] public section
namespace Parity
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 32000
open List.Vector

structure Tester where
  k : ℕ
  enough : 4 ≤ k
  block : RegBlock k

def testX (T : Tester) : Fin T.k := ⟨0,by have := T.enough; omega⟩
def testY (T : Tester) : Fin T.k := ⟨1,by have := T.enough; omega⟩
def testZ (T : Tester) : Fin T.k := ⟨2,by have := T.enough; omega⟩
def testOut (T : Tester) : Fin T.k := ⟨3,by have := T.enough; omega⟩

def instBlock (T : Tester) (n : ℕ) :=
  seqBlock (seqBlock (fillCell 2 n) T.block) (wipeBlock (testZ T))
def instProgram (T : Tester) (n : ℕ) := testBlock (instBlock T n) (testOut T)
def indexedProgram (T : Tester) (n : ℕ) (a : Bool) :=
  trialProgram (instProgram T n) (testX T) (testY T) a

def pairBank (u v : ℕ) : Bank := fun r => if r = 0 then u else if r = 1 then v else 0

theorem pair_view (T : Tester) (u v : ℕ) :
    viewBank T.k (pairBank u v) = argPair (testX T) (testY T) u v := by
  funext r
  simp [viewBank,pairBank,argPair,testX,testY,Fin.ext_iff]

theorem take_answer (T : Tester) (u v n : ℕ) (b : Bool)
    (h : realizesReg T.block (writeCell (pairBank u v) 2 n)
      (writeCell (writeCell (pairBank u v) 2 n) 3 (cond b 1 0))) :
    Answers (instProgram T n) (argPair (testX T) (testY T) u v) b
      ((instProgram T n).start,argPair (testX T) (testY T) u v) := by
  rw [← pair_view]
  have clean : writeCell (writeCell (writeCell (pairBank u v) 2 n) 3 (cond b 1 0)) (testZ T).val 0 =
      writeCell (pairBank u v) 3 (cond b 1 0) := by
    funext r; by_cases e : r = 2 <;> simp [testZ,writeCell,e,pairBank]
  have go := reg_seq (reg_seq (fill_cell (pairBank u v) 2 n rfl) h) (wipe_cell (testZ T) _)
  rw [clean] at go
  refine block_answers (instBlock T n) (testOut T) go _ _ ?_ ?_
  · cases b <;> rfl
  funext r
  by_cases e : r.val = 3
  · cases b <;> simp [changeRegs,shiftReg,testOut,viewBank,writeCell,pairBank,Fin.ext_iff,e]
  simp [changeRegs,shiftReg,testOut,viewBank,writeCell,Fin.ext_iff,e]

def testsFamily (T : Tester) (f : ℕ × ℕ × ℕ → Bool) :=
  ∀ n, TestsPairs (instProgram T n) (testX T) (testY T) (fun u v => f (n,u,v))

theorem primitive_tester {f : ℕ × ℕ × ℕ → Bool} (p : Primrec f) :
    ∃ T, testsFamily T f := by
  let F := fun w : VecN 3 => cond (f (w.get 2,w.get 0,w.get 1)) 1 0
  have pr : Primrec F :=
    (p.comp ((Primrec.vector_get.comp .id (.const 2)).pair
      ((Primrec.vector_get.comp .id (.const 0)).pair (Primrec.vector_get.comp .id (.const 1))))).cond
        (.const 1) (.const 0)
  obtain ⟨b,c⟩ := compile_primitive pr 3 Fin.val (fun i => i.isLt)
  obtain ⟨G,go⟩ := c (b+4) (by omega)
  let T : Tester := ⟨b+4,by omega,G⟩
  refine ⟨T,fun n => ⟨by intro h; have := congrArg Fin.val h; contradiction,fun u v => ?_⟩⟩
  apply take_answer
  have e : clearFrom (writeCell (pairBank u v) 2 n) 3 := by
    intro i h
    simp [writeCell,pairBank,show i ≠ 2 by omega,show i ≠ 1 by omega,show i ≠ 0 by omega]
  have eq : F (readArgs (writeCell (pairBank u v) 2 n) Fin.val) = cond (f (n,u,v)) 1 0 := by
    simp [F,readArgs,writeCell,pairBank]
  have ok := go _ e
  rw [eq] at ok
  exact ok

end Parity
