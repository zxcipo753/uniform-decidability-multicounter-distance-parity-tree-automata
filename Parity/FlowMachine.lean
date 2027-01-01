module
public import Parity.Machine

@[expose] public section
namespace Parity
variable {A X : Type} [Fintype X] [DecidableEq X]

theorem reads_diff (M N : Machine A) (w : ℕ → A) :
    reads (pairMachine M N (fun a b => !a && b)) w ↔ ¬ reads M w ∧ reads N w := by
  rw [reads_pair]
  simp only [Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,reads]

theorem reads_union (M N : Machine A) (w : ℕ → A) :
    reads (pairMachine M N (· || ·)) w ↔ reads M w ∨ reads N w := by
  rw [reads_pair]
  simp only [Bool.or_eq_true,reads]

def flowMachine (X : Type) [Fintype X] [DecidableEq X] (n : ℕ) : Machine (Flow X) :=
  Nat.rec
    ⟨Unit,Unit,inferInstance,inferInstance,inferInstance,inferInstance,
      (),fun _ _ => (),fun _ _ => (),fun _ => false⟩
    (fun _ rec =>
      let sub := preMachine (unused X) advanceAge (fun a w j => childFlow j a w)
        (someMachine (fun j (f : Fin (Fintype.card X) → Flow X) => f j) rec)
      let hit := flash (unused X) advanceAge (fun a w => decide (green a w))
      let cut := flash () (fun _ _ => ()) (fun _ (w : Flow X) => decide w.cut)
      pairMachine cut (pairMachine hit sub (· || ·)) (fun a b => !a && b))
    n

theorem flowMachine_zero (X : Type) [Fintype X] [DecidableEq X] :
    flowMachine X 0 = ⟨Unit,Unit,inferInstance,inferInstance,inferInstance,inferInstance,
      (),fun _ _ => (),fun _ _ => (),fun _ => false⟩ := rfl

theorem flowMachine_succ (X : Type) [Fintype X] [DecidableEq X] (s : ℕ) :
    flowMachine X (s + 1) =
      let sub := preMachine (unused X) advanceAge (fun a w j => childFlow j a w)
        (someMachine (fun j (f : Fin (Fintype.card X) → Flow X) => f j) (flowMachine X s))
      let hit := flash (unused X) advanceAge (fun a w => decide (green a w))
      let cut := flash () (fun _ _ => ()) (fun _ (w : Flow X) => decide w.cut)
      pairMachine cut (pairMachine hit sub (· || ·)) (fun a b => !a && b) := rfl

theorem flow_machine (s : ℕ) (w : ℕ → Flow X) (cont : ContinuousFlow w) (width : WidthAtMost w s) :
    reads (flowMachine X s) w ↔ Lasting w ∧ HasTail w := by
  induction s generalizing w with
  | zero =>
    refine iff_of_false (by dsimp only [flowMachine]; simp [reads]) ?_
    rintro ⟨_,x,a,path,_⟩
    have u := (cont.1 a _).mpr (path (a+1) (by omega)).1
    exact (width a).not_gt (Finset.card_pos.mpr ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,u⟩⟩)
  | succ s ih =>
    rw [flow_recursion cont]; dsimp only [flowMachine]; rw [reads_diff,reads_union,reads_flash,reads_flash,
      reads_pre,reads_some]
    simp only [decide_eq_true_eq]
    exact and_congr Iff.rfl (or_congr Iff.rfl
      (exists_congr fun j => ih _ (child_continuous cont j) (child_smaller width j)))

abbrev BuchiInput (X : Type) := (X → X → Bool) × (X → Bool)
def reachable (s : Finset X) (a : BuchiInput X) :=
  Finset.univ.filter fun y => ∃ x ∈ s, a.1 x y = true

def track (s : Finset X) (a : BuchiInput X) : Flow X :=
  ⟨fun x => x ∈ s,fun x => x ∈ reachable s a,fun x y => a.1 x y = true,fun x => a.2 x = true,
    False,fun _ => inferInstance,fun _ => inferInstance,fun _ _ => inferInstance,
    fun _ => inferInstance,inferInstance⟩

def buchiMachine (start : X) : Machine (BuchiInput X) :=
  preMachine {start} reachable track (flowMachine X (Fintype.card X))

theorem machine_buchi (start : X) (edge : A → X → X → Bool) (hit : X → Bool) (w : ℕ → A) :
    reads (buchiMachine start) (fun i => (edge (w i),hit)) ↔
    Buchi start (fun a x y => edge a x y = true) (fun x => hit x = true) w := by
  let v := fun i => (edge (w i),hit)
  let z := wordScan {start} reachable v
  let g := transmit {start} reachable track v
  have step : ∀ i y, y ∈ z (i+1) ↔ ∃ x ∈ z i, edge (w i) x y = true := by
    intro i y
    change y ∈ reachable (z i) (v i) ↔ _
    simp [reachable,v]
  have cont : ContinuousFlow g :=
    ⟨fun _ _ => Iff.rfl,fun i _ y h => (step i y).mp h⟩
  have live : Lasting g := fun h => (h 0).choose_spec.2
  have wid : WidthAtMost g (Fintype.card X) := fun _ => Finset.card_le_univ _
  rw [buchiMachine,reads_pre,flow_machine _ _ cont wid,and_iff_right live]
  constructor
  · rintro ⟨x,a,path,hits⟩
    induction a generalizing x with
    | zero =>
      have init : x 0 ∈ ({start} : Finset X) := (path 0 le_rfl).1
      exact ⟨x,Finset.mem_singleton.mp init,fun i => (path i (Nat.zero_le _)).2,hits⟩
    | succ a ih =>
      obtain ⟨y,m,e⟩ := (step a _).mp (path (a+1) le_rfl).1
      let u := fun i => if i = a then y else x i
      have after : ∀ i ≥ a+1, u i = x i := fun i h => ite_eq_right (by omega)
      apply ih u
      · intro i l
        rw [after (i+1) (by omega)]
        rcases l.eq_or_lt with rfl|lt
        · rw [show u a = y from ite_eq_left rfl]; exact ⟨m,e⟩
        · rw [after _ lt]; exact path _ lt
      · intro b
        obtain ⟨i,l,h⟩ := hits (a+b)
        exact ⟨i,by omega,by dsimp only; rw [after _ (by omega)]; exact h⟩
  · rintro ⟨x,init,path,hits⟩
    refine ⟨x,0,fun i _ => ⟨?_,path i⟩,hits⟩
    change x i ∈ z i
    induction i with
    | zero => exact Finset.mem_singleton.mpr init
    | succ i ih => exact (step i _).mpr ⟨x i,ih (Nat.zero_le _),path i⟩

end Parity
