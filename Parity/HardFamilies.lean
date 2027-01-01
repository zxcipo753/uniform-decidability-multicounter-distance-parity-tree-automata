module
public import Parity.PrimitiveMatrix
public import Parity.OneProofs
public import Parity.TwoPairReduction

@[expose] public section
namespace Parity
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 65536
open Nat.Partrec.Code Encodable Denumerable

def eventuallyFixed {S Q O R : Type} {k d : ℕ} (A : Mixed S Q O R k d) :=
  ∃ b, ∀ m ≥ b, ∀ t, mixedLevel A t m ↔ mixedLevel A t b

def uniformMixed {S Q O R : Type} {k d : ℕ} (A : Mixed S Q O R k d) :=
  ∃ n, ∀ t, mixedLevel A t n

theorem tester_finite (T : Tester) (n : ℕ) :
    Finite (Option ((Option (instBlock T n).Ctrl) ⊕ Bool)) := by
  let := (instBlock T n).finite
  infer_instance

open scoped Classical in
theorem event_families {f : NatTest} (h : Computable f) :
    ∃ T : Tester, ∀ n,
      (eventuallyFixed (oneTree (indexedProgram T n true) true false) ↔
        ∃ u, ∀ v, f (n,u,v) = true) ∧
      (eventuallyFixed (requestTree (indexedProgram T n true)) ↔
        ∃ u, ∀ v, f (n,u,v) = true) := by
  obtain ⟨T,e⟩ := event_tester h
  exact ⟨T,fun n => ⟨(alternating_reduction _).2.2.trans (e n),
    (two_pair_reduction _).2.2.trans (e n)⟩⟩

theorem halt_families {f : ℕ × ℕ → Bool} (h : Computable f) :
    ∃ T : Tester, ∀ n,
      (uniformMixed (oneTree (indexedProgram T n false) false false) ↔ ∃ v, f (n,v) = true) ∧
      (eventuallyFixed (oneTree (indexedProgram T n false) false true) ↔ ∃ v, f (n,v) = true) := by
  have test : Computable (fun x : ℕ × ℕ × ℕ => f (x.1,x.2.2)) :=
    h.comp (Computable.fst.pair (Computable.snd.comp .snd))
  obtain ⟨T,e⟩ := halt_tester test
  exact ⟨T,fun n => ⟨(uniform_reduction _).2.2.trans (e n),
    (tag_reduction _).2.2.2.2.2.trans (e n)⟩⟩

open scoped Classical in
theorem hard_relation :
    ∃ f : ℕ × ℕ → Bool, Primrec f ∧ ¬ ComputablePred (fun n => ∃ v, f (n,v) = true) := by
  let f := fun x : ℕ × ℕ => decide (evaln x.2 (ofNat Nat.Partrec.Code x.1) 0 ≠ none)
  have pr : Primrec f := (Primrec.eq.comp (primrec_evaln.comp
    ((Primrec.snd.pair ((Primrec.ofNat _).comp .fst)).pair (.const 0))) (.const none)).not.decide
  refine ⟨f,pr,?_⟩
  rintro ⟨d,p⟩
  have hc : ComputablePred (fun c : Nat.Partrec.Code => ∃ v, f (encode c,v) = true) :=
    ⟨fun c => d (encode c),p.comp Computable.encode⟩
  apply ComputablePred.halting_problem 0
  apply hc.of_eq
  intro c
  simp only [f,ofNat_encode,decide_eq_true_eq]
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨t,u⟩
    obtain ⟨v,e⟩ := Option.ne_none_iff_exists'.mp u
    exact ⟨v,evaln_complete.mpr ⟨t,e⟩⟩
  rintro ⟨v,e⟩
  obtain ⟨t,s⟩ := evaln_complete.mp e
  exact ⟨t,Option.ne_none_iff_exists'.mpr ⟨v,s⟩⟩

theorem undecidable_indices :
    ∃ T : Tester,
      (¬ ComputablePred (fun n => uniformMixed (oneTree (indexedProgram T n false) false false))) ∧
      (¬ ComputablePred (fun n => eventuallyFixed (oneTree (indexedProgram T n false) false true))) := by
  obtain ⟨f,p,bad⟩ := hard_relation
  obtain ⟨T,e⟩ := halt_families p.to_comp
  exact ⟨T,fun h => bad (h.of_eq (fun n => (e n).1)),fun h => bad (h.of_eq (fun n => (e n).2))⟩

end Parity
