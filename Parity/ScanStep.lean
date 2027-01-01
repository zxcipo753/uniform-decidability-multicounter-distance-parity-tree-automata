module
public import Parity.ScanLogic

@[expose] public section
namespace Parity
set_option maxHeartbeats 1400000

variable {Q : Type} {k : ℕ} (P : Program Q k) (a tag : Bool)
    (n : ℕ) (t : Tape k) (q : Q) (m : ℕ) (i j : Values k) (z : Flags k)

def keepScan (l : Lens k) :=
  scanAfter P a tag n t (tally l m i j) (advanceScan P a q l z)

theorem one_lens (e : t [] = some z) (l : Lens k) :
    canScan P a tag n t (scanning q l) (tally l m i j) ↔
      together a (keepScan P a tag n t q m i j z l)
        (checkLens a z (afford i j n) l) := by
  let f := fun u => scanAfter P a tag n t (tally l m i j)
    (if u && inspectFlag a z l then (waiting ((l.map Prod.snd).getD false),[])
      else advanceScan P a q l z)
  rw [scan_rule]
  simp only [scanning,scanMove,e,exists_const_iff,show Nonempty Bool from ⟨false⟩,true_and]
  rw [quantify_bits (k := k) a f]
  rcases l with _|⟨r,b⟩
  · cases a <;> simp [f,inspectFlag,checkLens,together,keepScan]
  by_cases h : b = seeFlag a (z r)
  · simp only [f,inspectFlag,Bool.false_and,Bool.true_and,beq_iff_eq,h,
      Bool.false_eq_true,↓reduceIte,Option.map_some,Option.getD_some,checkLens,compare_afford]
    rfl
  · cases a <;> simp [f,inspectFlag,checkLens,together,keepScan,h]

def afterChecks :=
  match P.next q z with
  | none => a = false
  | some (p,u) => checksAt P a tag n (descend t false) p (m+1) (countOp i u 1) (countOp j u 2)

def flagTest (a : Bool) (n : ℕ) (i j : Values k) (z : Flags k) :=
  quantifyScan a (fun r => afford i j n r (seeFlag a (z r)))

theorem checks_step (e : t [] = some z) :
    checksAt P a tag n t q m i j ↔
      together a (afterChecks P a tag n t q m i j z) (flagTest a n i j z) := by
  rw [checksAt,quantify_congr a (one_lens P a tag n t q m i j z e),combine_lenses]
  suffices h : quantifyScan a (keepScan P a tag n t q m i j z) ↔
      afterChecks P a tag n t q m i j z by rw [h]; rfl
  unfold afterChecks
  rw [show keepScan P a tag n t q m i j z = (fun l => scanAfter P a tag n t (tally l m i j) (advanceScan P a q l z)) from rfl]
  cases op : P.next q z with
  | none =>
    simp only [advanceScan,op,idle_result]
    cases a
    · exact ⟨fun _ => rfl,fun _ => ⟨none,rfl⟩⟩
    · exact ⟨fun h => Eq.symm (h none),fun h => by contradiction⟩
  | some c =>
    rcases c with ⟨p,u⟩
    simp only [advanceScan,op,checksAt]
    apply quantify_congr
    intro l
    exact scan_after P a tag n t _ _ _ _ (tally_step l m n i j u)

end Parity
