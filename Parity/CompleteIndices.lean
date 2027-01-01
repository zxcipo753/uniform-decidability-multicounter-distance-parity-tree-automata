module
public import Parity.IndexDegrees

@[expose] public section
namespace Parity
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 65536

def programEqualityAux (k : ℕ) : (n : ℕ) → DecidableEq (fillCell (k := k) 2 n).Ctrl
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n+1 =>
    let := programEqualityAux k n
    inferInstanceAs (DecidableEq ((fillCell (k := k) 2 n).Ctrl ⊕ Unit))

abbrev InputControl (T : Tester) (n : ℕ) :=
  Option ((Option (instBlock T n).Ctrl) ⊕ Bool)

def programEquality (T : Tester) [DecidableEq T.block.Ctrl] (n : ℕ) :
    DecidableEq (InputControl T n) :=
  let := programEqualityAux T.k n
  inferInstanceAs (DecidableEq (Option ((Option
    (((fillCell (k := T.k) 2 n).Ctrl ⊕ T.block.Ctrl) ⊕ Option Unit)) ⊕ Bool)))

def indexedPair (T : Tester) [DecidableEq T.block.Ctrl] (n : ℕ) :=
  @requestTree (InputControl T n) T.k (programEquality T n) (indexedProgram T n true)

theorem index_stabilization :
    ∃ T : Tester, ∀ [DecidableEq T.block.Ctrl],
      completeTwo (fun n => eventuallyFixed (oneTree (indexedProgram T n true) true false)) ∧
      completeTwo (fun n => eventuallyFixed (indexedPair T n)) ∧
      ∀ n, (∀ i t, mixedLevel (indexedPair T n) t i → mixedLevel (indexedPair T n) t (i+1)) ∧
        (∃ t, ∀ i, ¬mixedLevel (indexedPair T n) t i) ∧
        (∀ i t, mixedLevel (oneTree (indexedProgram T n true) true false) t i →
          mixedLevel (oneTree (indexedProgram T n true) true false) t (i+1)) ∧
        (∃ t, ∀ i, ¬mixedLevel (oneTree (indexedProgram T n true) true false) t i) := by
  obtain ⟨T,h⟩ := event_tester avoid_computable
  refine ⟨T,?_⟩
  intro eqT
  refine ⟨event_projection (fun n => (alternating_reduction _).2.2.trans (h n)),
    event_projection (fun n => ?_),fun n => ?_⟩
  · let := programEquality T n
    exact (two_pair_reduction (indexedProgram T n true)).2.2.trans (h n)
  let := programEquality T n
  have a := alternating_reduction (indexedProgram T n true)
  have b := two_pair_reduction (indexedProgram T n true)
  exact ⟨b.1,b.2.1,a.1,a.2.1⟩

theorem index_universality :
    ∃ T : Tester,
      completeOne (fun n => uniformMixed (oneTree (indexedProgram T n false) false false)) ∧
      completeOne (fun n => eventuallyFixed (oneTree (indexedProgram T n false) false true)) ∧
      RegularLanguage (tagSet T.k) ∧ (∃ t, t ∈ tagSet T.k) ∧ (∃ t, t ∉ tagSet T.k) ∧
      ∀ n, (∀ t, ∃ i, mixedLevel (oneTree (indexedProgram T n false) false false) t i) ∧
        (∀ t, (∃ i, mixedLevel (oneTree (indexedProgram T n false) false true) t i) ↔
            t ∈ tagSet T.k) ∧
        (∀ tag i t, mixedLevel (oneTree (indexedProgram T n false) false tag) t i →
          mixedLevel (oneTree (indexedProgram T n false) false tag) t (i+1)) := by
  obtain ⟨T,h⟩ := halt_families find_computable
  have tag := tag_reduction (indexedProgram T 0 false)
  refine ⟨T,search_projection (fun n => (h n).1),search_projection (fun n => (h n).2),
    tag.2.1,tag.2.2.1,tag.2.2.2.1,fun n => ?_⟩
  exact ⟨(uniform_reduction _).2.1,(tag_reduction _).2.2.2.2.1,
    fun tag i => nd_monotone _ tag i _ (Nat.le_succ i)⟩

end Parity
