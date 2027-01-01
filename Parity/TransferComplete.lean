module
public import Parity.TransferSound

@[expose] public section
namespace Parity
set_option maxHeartbeats 2000000
variable {X T Y : Type} {D : ℕ}
variable (G : TransferGraph X T Y) (pos : 0 < D) (test : ℕ → Bool) (w : ℕ → Bool) (n : ℕ)

theorem push_complete (p : X) (a : T) (t u y : ℕ) (sum : t + u = n)
    (out : outputOf (G.machine p a) u = some y)
    (rest : ∀ i, Arrives (transferMachine G pos test) w n i
      (some (entryNode (G.target p a))) (pairValues y 0)) :
    ∀ i, Arrives (transferMachine G pos test) w n i
      (some (pushNode p a (G.machine p a).start)) (pairValues 0 t) := by
  let M := G.machine p a
  have h : ∀ j ≤ u, ∀ i, Arrives (transferMachine G pos test) w n i
      (some (pushNode p a (scanUnary M j).1)) (pairValues (scanUnary M j).2 (t+j)) := by
    intro j le
    induction le using Nat.decreasingInduction with
    | self =>
      intro i
      cases f : M.last (scanUnary M u).1 with
      | none =>
        change outputOf M u = _ at out
        simp [outputOf,f] at out
      | some c =>
        change outputOf M u = _ at out
        simp only [outputOf,f,Option.map_some,Option.some.injEq] at out
        refine .step (false,none) (y := pairValues y 0) ?_ ?_
        · simp only [transferMachine,pushNode,Bool.false_eq_true,↓reduceIte]
          change execute pairSigns n _ (match M.last (scanUnary M u).1 with
            | none => (some (deadNode (D := D) (X := X) (T := T) (Y := Y)),[])
            | some b => (some (entryNode (G.target p a)),outputList b ++ closeC)).2 = _
          rw [f]
          exact (push_end n _ _ _).trans (by rw [ite_eq_left sum,out])
        · simp only [transferMachine,pushNode,Bool.false_eq_true,↓reduceIte]
          unfold M at f
          rw [f]
          exact rest _
    | of_succ j _ ih =>
      intro i
      refine .step (true,none) (y := pairValues (scanUnary M (j+1)).2 (t+(j+1))) ?_ (ih _)
      rw [← Nat.add_assoc]
      exact push_up n _ _ _
  exact h 0 (Nat.zero_le _)

theorem delay_complete (p : X) (a : Option T) (x t : ℕ)
    (endStep : ∀ i, Arrives (transferMachine G pos test) w n i
      (some (waitNode p a)) (pairValues (x+t) t)) :
    ∀ i, Arrives (transferMachine G pos test) w n i
      (some (waitNode p a)) (pairValues x 0) := by
  have h : ∀ j ≤ t, ∀ i, Arrives (transferMachine G pos test) w n i
      (some (waitNode p a)) (pairValues (x+j) j) := by
    intro j le
    induction le using Nat.decreasingInduction with
    | self => exact endStep
    | of_succ j _ ih => exact fun i => .step (true,none) (both_up n _ _) (ih (i+1))
  exact h 0 (Nat.zero_le _)

theorem select_arc (p : X) (a : Option T) (x : ℕ) (ok : permitArc G p a = true)
    (run : ∀ i, Arrives (transferMachine G pos test) w n i
      (some (waitNode p a)) (pairValues x 0)) :
    ∀ i, Arrives (transferMachine G pos test) w n i (some (entryNode p)) (pairValues x 0) := by
  intro i
  refine .step (false,a) (y := pairValues x 0) ?_ ?_ <;>
    simp only [transferMachine,entryNode,ok,↓reduceIte]
  · rfl
  exact run _

theorem arcs_complete (p : X) (x : ℕ) (paid : graphPaid G n p x) :
    ∀ i, Arrives (transferMachine G pos test) w n i (some (entryNode p)) (pairValues x 0) := by
  obtain ⟨l,path,ok⟩ := paid
  induction path generalizing x with
  | @done p last =>
    obtain ⟨l,rfl⟩ := (last_transfer ..).mp ok
    refine select_arc G pos test w n p none 1 last
      (delay_complete G pos test w n _ _ _ (n-1) ?_)
    intro i
    exact .step (false,none) ((terminal_list n (1+(n-1)) (n-1)).trans
      (by rw [ite_eq_left (by constructor <;> omega)])) .done
  | @cons p a l en _ ih =>
    obtain ⟨y,⟨t,u,⟨lo,hi⟩,out,l',h'⟩,next⟩ := ok
    refine select_arc G pos test w n p (some a) x en
      (delay_complete G pos test w n _ _ _ t ?_)
    intro i
    exact .step (false,none) ((finish_a n (x+t) t).trans (by rw [ite_eq_left (by omega)]))
      (push_complete G pos test w n p a t u y (by omega) out (ih y next) _)

theorem transfer_complete (h : parsedInput G D test w n) :
    Arrives (transferMachine G pos test) w n 0 (some (transferMachine G pos test).start) 0 := by
  obtain ⟨x,⟨prefixW,delim⟩,positive,ok,paid⟩ := h
  let node := fun i => scanNode (decide (0 < i)) (⟨i % D,Nat.mod_lt _ pos⟩ : Fin D)
      (X := X) (T := T) (Y := Y)
  have h : ∀ i ≤ x, Arrives (transferMachine G pos test) w n i (some (node i)) (pairValues i 0) := by
    intro i le
    induction le using Nat.decreasingInduction with
    | self =>
      refine .step (false,none) (y := pairValues x 0) ?_ ?_ <;>
        simp only [transferMachine,node,scanNode,delim,decide_eq_true positive,ok,
          Bool.and_self,↓reduceIte]
      · rfl
      exact arcs_complete G pos test w n G.entry x paid _
    | of_succ i l ih =>
      refine .step (false,none) (y := pairValues (i+1) 0) ?_ ?_ <;>
        simp only [transferMachine,node,scanNode,prefixW i l,Bool.false_eq_true,↓reduceIte]
      · exact up_a n i 0
      simp only [node,scanNode,Nat.succ_pos,decide_true,Nat.mod_add_mod] at ih ⊢
      exact ih
  have z : pairValues 0 0 = 0 := by funext i; simp [pairValues]
  have r := h 0 (Nat.zero_le _)
  simpa [node,transferMachine,z] using r

theorem transfer_language (t : Tree Bool) :
    mixedLevel (onSpine (transferMachine G pos test)) t n ↔ parsedInput G D test (t ∘ down) n :=
  (spine_exact ..).trans ⟨transfer_sound G pos test _ n,transfer_complete G pos test _ n⟩

end Parity
