module
public import Parity.ResourceProofs
@[expose] public section
namespace Parity
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 65536

def altProblem (w : ℕ → RawTable 2) (x : ℕ) :=
  singlePair (w x) ∧ eventuallyFixed (interpretTable (w x))

def ndProblem (w : ℕ → RawTable 2) (x : ℕ) :=
  singlePair (w x) ∧ byDirection (w x) ∧ uniformMixed (interpretTable (w x))

def pairProblem (w : ℕ → RawTable 4) (x : ℕ) :=
  twoPair (w x) ∧ increasingLevels (interpretTable (w x)) ∧
    eventuallyFixed (interpretTable (w x))

theorem single_prim {w : ℕ → RawTable 2} (hw : Primrec w) :
    PrimrecPred (fun i => singlePair (w i)) :=
  test_id (single_test ((Via.base id).map hw))

theorem nd_prim {w : ℕ → RawTable 2} (hw : Primrec w) :
    PrimrecPred (fun i => byDirection (w i)) :=
  test_id (direction_test ((Via.base id).map hw))

theorem pair_prim {w : ℕ → RawTable 4} (hw : Primrec w) :
    PrimrecPred (fun i => twoPair (w i)) :=
  test_id (two_test ((Via.base id).map hw))

theorem stable_matrix {k : ℕ} {w : ℕ → RawTable k} (hw : Primrec w) :
    PrimrecPred (fun x : ℕ × ℕ × ℕ => x.2.2 < x.2.1 ∨
      ∀ t, mixedLevel (interpretTable (w x.1)) t x.2.2 ↔
        mixedLevel (interpretTable (w x.1)) t x.2.1) :=
  (Primrec.nat_lt.comp (Primrec.snd.comp .snd) (Primrec.fst.comp .snd)).or
    ((equal_prim k w hw).comp (Primrec.fst.pair ((Primrec.snd.comp .snd).pair (Primrec.fst.comp .snd))))

theorem increasing_matrix {k : ℕ} {w : ℕ → RawTable k} (hw : Primrec w) :
    PrimrecPred (fun x : ℕ × ℕ × ℕ => ∀ t, mixedLevel (interpretTable (w x.1)) t x.2.2 →
      mixedLevel (interpretTable (w x.1)) t (x.2.2+1)) :=
  (included_prim k w hw).comp (Primrec.fst.pair
    ((Primrec.snd.comp .snd).pair (Primrec.succ.comp (Primrec.snd.comp .snd))))

theorem alt_upper {w : ℕ → RawTable 2} (hw : Primrec w) : SigmaTwoSet (altProblem w) := by
  have p := ((single_prim hw).comp (Primrec.fst (β := ℕ × ℕ))).and (stable_matrix hw)
  refine ⟨_,p.decide.to_comp,fun x => ?_⟩
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨ok,b,h⟩
    exact ⟨b,fun m => ⟨ok,or_iff_not_imp_left.mpr fun l => h m (Nat.le_of_not_lt l)⟩⟩
  rintro ⟨b,h⟩
  exact ⟨(h 0).1,b,fun m l => (h m).2.resolve_left (Nat.not_lt_of_ge l)⟩

theorem nd_upper {w : ℕ → RawTable 2} (hw : Primrec w) : SigmaOneSet (ndProblem w) := by
  have p := ((single_prim hw).comp (Primrec.fst (β := ℕ))).and
    (((nd_prim hw).comp .fst).and (universal_prim 2 w hw))
  refine ⟨_,p.decide.to_comp,fun x => ?_⟩
  simp only [decide_eq_true_eq]
  exact ⟨fun ⟨s,d,n,h⟩ => ⟨n,s,d,h⟩,fun ⟨n,s,d,h⟩ => ⟨s,d,n,h⟩⟩

theorem pair_upper {w : ℕ → RawTable 4} (hw : Primrec w) : SigmaTwoSet (pairProblem w) := by
  have p := ((pair_prim hw).comp (Primrec.fst (β := ℕ × ℕ))).and
    ((increasing_matrix hw).and (stable_matrix hw))
  refine ⟨_,p.decide.to_comp,fun x => ?_⟩
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨ok,inc,b,h⟩
    exact ⟨b,fun m => ⟨ok,inc m,or_iff_not_imp_left.mpr fun l => h m (Nat.le_of_not_lt l)⟩⟩
  rintro ⟨b,h⟩
  exact ⟨(h 0).1,fun i => (h i).2.1,b,fun m l => (h m).2.2.resolve_left (Nat.not_lt_of_ge l)⟩

theorem write_one {w : ℕ → RawTable 2} (hw : StandardDecoder 2 w) (T : Tester)
    (a tag : Bool) :
    ∃ g : ℕ → ℕ, Primrec g ∧ ∀ i, ∃ f :
      TableIso (oneTree (indexedProgram T i a) a tag) (interpretTable (w (g i))),
        (w (g i)).1.1 = (Book.const (Option (Flags T.k))).keys.length ∧
        ∀ x, (f.letter x).val = (Book.const (Option (Flags T.k))).rank x := by
  obtain ⟨B,pc,ne,⟨h⟩⟩ := indexed_labels T a
  cases a
  · exact compiled_family (R := Bool) (oneLabels h false tag) hw
  · exact compiled_family (R := Pick T.k) (oneLabels h true tag) hw

theorem write_two {w : ℕ → RawTable 4} (hw : StandardDecoder 4 w) (T : Tester)
    [DecidableEq T.block.Ctrl] :
    ∃ g : ℕ → ℕ, Primrec g ∧ ∀ i, Nonempty (TableIso (indexedPair T i) (interpretTable (w (g i)))) := by
  obtain ⟨B,pc,ne,⟨h⟩⟩ := indexed_labels T true
  let := (⟨by have := T.enough; omega⟩ : NeZero T.k)
  let := (programEquality T : ∀ i, DecidableEq (InputControl T i))
  obtain ⟨g,p,hg⟩ := compiled_family (requestLabels (Q := InputControl T) h) hw
  exact ⟨g,p,fun i => ⟨(hg i).choose⟩⟩

end
end Parity
