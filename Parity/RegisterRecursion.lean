module
public import Parity.RegisterLoop

@[expose] public section
namespace Parity
open List.Vector
set_option maxHeartbeats 2200000

theorem reg_prec {n : ℕ} {f : VecN n → ℕ} {g : VecN (n+2) → ℕ}
    (hf : buildsReg f) (hg : buildsReg g) :
    buildsReg (fun v : VecN (n+1) =>
      v.head.rec (f v.tail) (fun j w => g (j ::ᵥ w ::ᵥ v.tail))) := by
  intro d p small
  let r := fun i : Fin n => p i.succ
  have rs : ∀ i, r i < d := fun i => small i.succ
  obtain ⟨a,bases⟩ := hf (d+2) r (fun i => (rs i).trans (by omega))
  have ls : ∀ i, loopSources d r i < d+3 := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [loopSources]
    refine Fin.cases ?_ (fun b => ?_) j
    · simp [loopSources]
    simp [loopSources]; have := rs b; omega
  obtain ⟨b,body⟩ := hg (d+3) _ ls
  refine ⟨max (max a b) (d+4),fun k l => ?_⟩
  obtain ⟨A,base⟩ := bases k (by omega)
  obtain ⟨B,step⟩ := body k (by omega)
  let src : Fin k := ⟨p 0,by have := small 0; omega⟩
  let i : Fin k := ⟨d,by omega⟩
  let tmp : Fin k := ⟨d+1,by omega⟩
  let acc : Fin k := ⟨d+2,by omega⟩
  let out : Fin k := ⟨d+3,by omega⟩
  let G := seqBlock (seqBlock B (returnBlock (d+2) out))
    (seqBlock (cellBlock d 2) (cellBlock (d+1) 1))
  refine ⟨seqBlock (seqBlock (seqBlock (dupBlock src tmp d) A) (repeatBlock i G))
    (returnBlock d acc),fun s clear => ?_⟩
  let N := s (p 0)
  let V := readArgs s r
  let val : ℕ → ℕ := fun j => j.rec (f V) (fun b w => g (b ::ᵥ w ::ᵥ V))
  let S := fun j => loopBank s d N j (val j)
  have start : realizesReg (dupBlock src tmp d) s (loopBase s d N 0) := by
    rw [loop_zero clear]
    exact dup_reg src tmp d s (small 0) (Nat.lt_succ_self _) (clear d le_rfl)
      (clear _ (Nat.le_succ _))
  have e : readArgs (loopBase s d N 0) r = V := by
    rw [loop_zero clear]
    exact congrArg ofFn (funext fun j => by simp [writeCell,(rs j).ne])
  have init := base _ (loop_low clear N 0)
  rw [e] at init
  have first : realizesReg A (loopBase s d N 0) (S 0) := init
  have mid : realizesReg (repeatBlock i G) (S 0) (S N) := by
    apply repeat_bank i S N
    · intro j lt
      refine ⟨by simp [i,S,loopBank,loopBase,writeCell]; omega,?_⟩
      have go := step (S j) (loop_high clear N j (val j))
      have q : readArgs (S j) (loopSources d r) = j ::ᵥ val j ::ᵥ V := loop_sources rs N j _
      rw [q] at go
      exact reg_seq (reg_seq go (loop_acc clear N j (val j) (val (j+1)) out.isLt))
        (loop_tick s d N j (val (j+1)))
    · simp [i,S,loopBank,loopBase,writeCell]
  have eh : (readArgs s p).head = N := by
    rw [← get_zero]; simp [readArgs,N]
  have et : (readArgs s p).tail = V := by
    apply List.Vector.ext
    intro j
    simp [V,r,readArgs]
  simp only [eh,et]
  refine reg_seq (reg_seq (reg_seq start first) mid)
    (return_reg (s := s) (t := loopBase s d N N) acc (val N) (by simp [acc])
      ?_ clear (loop_low clear N N))
  intro j w
  simp [loopBase,writeCell,w.ne,show j ≠ d+1 by omega]

theorem compile_primitive {n : ℕ} {f : VecN n → ℕ} (h : Primrec f) : buildsReg f := by
  replace h := Nat.Primrec'.of_prim h
  induction h with
  | zero => exact reg_zero
  | succ => exact reg_succ
  | get i => exact reg_get i
  | comp g _ _ hf hg => exact reg_comp g hf hg
  | prec _ _ hf hg => exact reg_prec hf hg

end Parity
