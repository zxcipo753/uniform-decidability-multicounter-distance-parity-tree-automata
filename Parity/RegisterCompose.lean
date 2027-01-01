module
public import Parity.RegisterVector

@[expose] public section
namespace Parity
open List.Vector
set_option maxHeartbeats 2000000
variable {m n k : ℕ}

def returnBlock (d : ℕ) (i : Fin k) :=
  seqBlock (wipeRange k d (i.val-d)) (moveBlock i d)

theorem return_reg {d : ℕ} (i : Fin k) {s t : Bank} (y : ℕ) (le : d < i.val)
    (h : ∀ j < d, t j = s j) (cs : clearFrom s d) (ct : clearFrom t i.val) :
    realizesReg (returnBlock d i) (writeCell t i.val y) (writeCell s d y) := by
  let v := erased (writeCell t i.val y) d (i.val-d)
  have e : v d = 0 := by simp [v,erased,show d < d + (i.val - d) by omega]
  have f : v i.val = y := by
    simp [v,erased,writeCell,show ¬i.val < d + (i.val - d) by omega]
  have same : writeCell v i.val 0 = s := by
    funext j
    by_cases b : j < d
    · simp [writeCell,v,erased,h j b,show j ≠ i.val by omega,show ¬d ≤ j by omega]
    rw [cs _ (by omega)]
    by_cases a : i.val < j
    · simp [writeCell,v,erased,ct j a.le,show j ≠ i.val by omega]
    simp only [writeCell,v,erased]
    split_ifs <;> first | rfl | omega
  have go := move_reg i d v le.ne' e
  rw [same,f] at go
  exact reg_seq (wipe_range k d (i.val-d) _ (by omega)) go

theorem reg_comp {f : VecN n → ℕ} (g : Fin n → VecN m → ℕ)
    (hf : buildsReg f) (hg : ∀ i, buildsReg (g i)) :
    buildsReg (fun v => f (ofFn (fun i => g i v))) := by
  intro d p small
  let dst := fun i : Fin n => d+1+i.val
  obtain ⟨b,bodies⟩ := gather_args g hg (d+1) p (fun r => (small r).trans (by omega)) n le_rfl
  obtain ⟨c,outer⟩ := hf (d+1+n) dst (fun i => by unfold dst; omega)
  refine ⟨max (max b c) (d+1+n+1),fun k l => ?_⟩
  obtain ⟨A,run⟩ := bodies k (by omega)
  obtain ⟨B,use⟩ := outer k (by omega)
  let i : Fin k := ⟨d+1+n,by omega⟩
  refine ⟨seqBlock (seqBlock A B) (returnBlock d i),fun s z => ?_⟩
  obtain ⟨t,h,keep,output,clear⟩ := run s (fun j e => z j (by omega))
  have e : readArgs t dst = ofFn (fun r => g r (readArgs s p)) :=
    congrArg ofFn (funext fun r => output r r.isLt)
  have go := use t clear
  rw [e] at go
  exact reg_seq (reg_seq h go) (return_reg i _ (show d < d+1+n by omega)
    (fun j w => keep j (by omega)) z clear)

end Parity
