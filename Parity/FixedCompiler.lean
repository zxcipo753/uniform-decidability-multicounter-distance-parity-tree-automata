module
public import Parity.CompileGame
public import Parity.LiftPolicy

@[expose] public section
namespace Parity
variable {A X Q C : Type} {d r : ℕ}

def parityMachine [DecidableEq X] [Fintype X] (start : X)
    (move : A → X → X → Fin (d+1) → Prop) (dec : ∀ a x y j, Decidable (move a x y j)) :
    Machine A :=
  let graph := fun j a (x y : X × Bool × Bool) =>
    @decide (guessPeak move j a x y) (by
      unfold guessPeak
      let _ := dec
      infer_instance)
  someMachine (fun (j : Fin (d+1)) a => (graph j a,fun x : X × Bool × Bool => x.2.2))
    (buchiMachine (start,false,false))

theorem machine_parity [DecidableEq X] [Fintype X] (start : X)
    (move : A → X → X → Fin (d+1) → Prop) (dec : ∀ a x y j, Decidable (move a x y j))
    (w : ℕ → A) : reads (parityMachine start move dec) w ↔ ParityPath start move w := by
  rw [parity_buchi,parityMachine,reads_some]
  apply exists_congr
  intro j
  let _ := dec
  let graph := fun a (x y : X × Bool × Bool) =>
    @decide (guessPeak move j a x y) (by unfold guessPeak; infer_instance)
  apply (machine_buchi (start,false,false) graph (fun x => x.2.2) w).trans
  simp only [graph,decide_eq_true_eq]

abbrev CappedPath (Q C : Type) (n : ℕ) := Q × (C → Fin (n+1))

def cappedMove (letter : A → Letter Q C r) (n : ℕ) (a : A)
    (x y : CappedPath Q C n) (j : Fin (r+1)) :=
  ∃ l, (letter a).edge x.1 y.1 l ∧ j.val = l.1.val - 1 ∧
    (fun c => (y.2 c).val) = updateAll l (fun c => (x.2 c).val)

theorem capped_path (p : Q) (letter : A → Letter Q C r) (n : ℕ) (w : ℕ → A) :
    ParityPath (p,fun _ => 0) (cappedMove letter n) w ↔ AcceptFrom (letter ∘ w) n 0 p 0 := by
  constructor
  · rintro ⟨x,h,init,steps,win⟩
    choose l path pri val using steps
    refine ⟨fun i => (x i).1,fun i c => ((x i).2 c).val,l,congrArg Prod.fst init,?_,
      fun i _ => ⟨path i,val i,fun c => Nat.le_of_lt_succ ((x i).2 c).isLt⟩,
      (wins_congr 0 (fun i _ => pri i)).mp win⟩
    dsimp only; rw [init]; rfl
  · rintro ⟨x,v,l,init,zero,path,win⟩
    let z := fun i c => (⟨v i c,Nat.lt_succ_of_le ((path i (Nat.zero_le i)).2.2 c)⟩ : Fin (n+1))
    refine ⟨fun i => (x i,z i),fun i => ⟨(l i).1.val-1,by have := (l i).1.isLt; omega⟩,
      Prod.ext init ?_,fun i => ⟨l i,(path i (Nat.zero_le i)).1,rfl,(path i (Nat.zero_le i)).2.1⟩,win⟩
    funext c
    apply Fin.ext
    change v 0 c = 0
    rw [zero]; rfl

variable [Fintype Q] [DecidableEq Q] [Fintype C] [DecidableEq C]

def capMachine (p : Q) (letter : A → Letter Q C r)
    (ed : ∀ a x y l, Decidable ((letter a).edge x y l)) (n : ℕ) : Machine A :=
  parityMachine (p,fun _ => 0) (cappedMove letter n) (by
    intro a x y j
    unfold cappedMove
    let _ := ed
    infer_instance)

theorem fixed_compiled (p : Q) (letter : A → Letter Q C r)
    (ed : ∀ a x y l, Decidable ((letter a).edge x y l)) (n : ℕ) (w : ℕ → A) :
    reads (capMachine p letter ed n) w ↔ AcceptFrom (letter ∘ w) n 0 p 0 := by
  rw [capMachine,machine_parity,capped_path]

end Parity
