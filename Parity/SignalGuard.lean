module
public import Parity.PublicSignals
public import Parity.StrategyGraph

@[expose] public section
namespace Parity

variable {A X J K : Type}
theorem reads_implies (M N : Machine A) (w : ℕ → A) :
    reads (pairMachine M N (fun a b => !a || b)) w ↔ (reads M w → reads N w) := by
  rw [reads_pair]
  simp only [Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,reads]
  exact or_iff_not_imp_left.trans (by rw [not_not])

variable [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

def guardedSignal (x : X) (J K : Type) [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    (G : Machine A) : Machine (A × Signal X J K) :=
  pairMachine (someMachine (fun j s => s.2.2.1 j) streetFailure)
    (pairMachine (preMachine () (fun _ _ => ()) (fun _ s => s.2.1) persist)
      (pairMachine (preMachine () (fun _ _ => ()) (fun _ s => s.1) G)
        (someMachine (fun k s => s.2.2.2 k) (buchiMachine x)) (fun a b => !a || b))
      (· && ·)) (fun a b => !a && b)

theorem guard_signal (x : X) (G : Machine A) (w : ℕ → A × Signal X J K) :
    reads (guardedSignal x J K G) w ↔
    (∀ j, Often (fun i => ((w i).2.2.1 j).1 = true) →
      Often (fun i => ((w i).2.2.1 j).2 = true)) ∧
    (∀ i, (w i).2.1 = true) ∧
    (reads G (fun i => (w i).1) → ∃ k, reads (buchiMachine x) (fun i => (w i).2.2.2 k)) := by
  rw [guardedSignal,reads_diff,reads_inter,reads_implies,reads_pre,reads_pre,reads_persist,
    reads_some,reads_some]
  apply and_congr _ Iff.rfl
  simp only [reads_failure,Function.comp_apply]
  exact ⟨fun h j a => Classical.byContradiction fun b => h ⟨j,b,a⟩,
    fun h ⟨j,b,a⟩ => b (h j a)⟩

open scoped Classical
variable {Q C : Type} {r m : ℕ}
abbrev BitLetter (Q C : Type) (r : ℕ) := BinaryMat Q (Label C r)

noncomputable def asBinary (Q C : Type) (r : ℕ) : Letter Q C r ≃ BitLetter Q C r :=
  (bitEquiv Q (Label C r)).symm.trans (binaryEquiv Q (Label C r))

noncomputable def encodeGroup (Q C : Type) (r : ℕ) :
    GroupState (Letter Q C r) ≃ GroupState (BitLetter Q C r) :=
  Equiv.prodCongr (Equiv.optionCongr (Equiv.prodCongr (Equiv.refl Bool) (asBinary Q C r)))
    (Equiv.refl Bool)

noncomputable def groupCode (p q : Q) (st : Prop) (a : FactorInput (Letter Q C r)) :
    BuchiInput (GroupState (BitLetter Q C r)) :=
  let e := (encodeGroup Q C r).symm
  (fun x y => decide (st ∧ groupEdge (loopTest p q) a (e x) (e y)),fun x => (e x).2)

set_option synthInstance.maxSize 8192 in
theorem group_code [Fintype Q] [DecidableEq Q] [Fintype C] [DecidableEq C]
    (p q : Q) (st : Prop) (w : ℕ → FactorInput (Letter Q C r)) :
    reads (buchiMachine (none,false)) (groupCode p q st ∘ w) ↔ st ∧ Pieces (loopTest p q) w := by
  let e := encodeGroup Q C r
  let move := fun a => (groupCode p q st (r := r) (C := C) a).1
  apply (machine_buchi (none,false) move (fun x => (e.symm x).2) w).trans
  rw [← pieces_iff,← group_run]
  simp only [Buchi,move,groupCode,decide_eq_true_eq]
  constructor
  · rintro ⟨x,init,path,hit⟩
    exact ⟨(path 0).1,e.symm ∘ x,by rw [Function.comp_apply,init]; rfl,fun i => (path i).2,hit⟩
  · rintro ⟨ok,x,init,path,hit⟩
    refine ⟨e ∘ x,by rw [Function.comp_apply,init]; rfl,?_,?_⟩
    · intro i
      simpa only [Function.comp_apply,e,Equiv.symm_apply_apply] using And.intro ok (path i)
    · simpa only [Function.comp_apply,e,Equiv.symm_apply_apply] using hit

end Parity
