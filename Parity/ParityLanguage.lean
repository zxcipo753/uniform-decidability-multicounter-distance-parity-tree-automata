module
public import Parity.Determinize

@[expose] public section
namespace Parity
open scoped Classical
variable {A X : Type} {d : ℕ}

def Buchi (start : X) (edge : A → X → X → Prop) (hit : X → Prop) (w : ℕ → A) :=
  ∃ x : ℕ → X, x 0 = start ∧ (∀ i, edge (w i) (x i) (x (i+1))) ∧
    Often (fun i => hit (x (i+1)))

theorem buchi_test [Fintype X] (start : X) (edge : A → X → X → Prop) (hit : X → Prop) :
    WordTest (Buchi start edge hit) := by
  let f := fun s : Finset X => fun a => Finset.univ.filter fun y => ∃ x ∈ s, edge a x y
  let o := fun s : Finset X => fun a => (⟨fun x => x ∈ s,fun x => x ∈ f s a,
    edge a,hit,False,fun _ => inferInstance,fun _ => inferInstance,
    fun _ _ => inferInstance,fun _ => inferInstance,inferInstance⟩ : Flow X)
  obtain ⟨P,p,eq⟩ := flow_detector X (Fintype.card X)
  apply test_congr (test_preimage {start} f o p)
  intro w
  let z := wordScan {start} f w
  let g := transmit {start} f o w
  have step : ∀ i y, y ∈ z (i+1) ↔ ∃ x ∈ z i, edge (w i) x y := by
    intro i y
    change y ∈ f (z i) (w i) ↔ _
    simp [f]
  have cont : ContinuousFlow g :=
    ⟨fun _ _ => Iff.rfl,fun i _ y h => (step i y).mp h⟩
  have live : Lasting g := fun h => (h 0).choose_spec.2
  have wid : WidthAtMost g (Fintype.card X) := fun _ => Finset.card_le_univ _
  change P g ↔ _
  rw [eq _ cont wid,and_iff_right live]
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

def ParityPath (start : X) (move : A → X → X → Fin (d+1) → Prop) (w : ℕ → A) :=
  ∃ (x : ℕ → X) (p : ℕ → Fin (d+1)), x 0 = start ∧
    (∀ i, move (w i) (x i) (x (i+1)) (p i)) ∧ Wins (fun i => (p i).val)

def guessPeak (move : A → X → X → Fin (d+1) → Prop) (j : Fin (d+1)) (a : A)
    (x y : X × Bool × Bool) :=
  ∃ p, move a x.1 y.1 p ∧ (x.2.1 = true → y.2.1 = true) ∧
    (y.2.1 = true → p.val ≤ j.val) ∧
    (y.2.2 = true ↔ y.2.1 = true ∧ p = j ∧ j.val%2 = 0)

theorem parity_buchi (start : X) (move : A → X → X → Fin (d+1) → Prop) (w : ℕ → A) :
    ParityPath start move w ↔ ∃ j, Buchi (start,false,false) (guessPeak move j)
      (fun x => x.2.2 = true) w := by
  constructor
  · rintro ⟨x,p,init,edge,h,even,⟨n,low⟩,high⟩
    obtain ⟨i,_,k⟩ := high 0
    let j : Fin (d+1) := ⟨h,k ▸ (p i).isLt⟩
    let z := fun i => (x i,decide (n < i),decide (n < i ∧ p (i-1) = j))
    refine ⟨j,z,by simp [z,init],fun i => ⟨p i,edge i,?_,?_,?_⟩,?_⟩
    · simp only [z,decide_eq_true_eq]; omega
    · simp only [z,decide_eq_true_eq]; exact fun l => low i (by omega)
    · simp [z,show j.val%2 = 0 from even]
    · intro a
      obtain ⟨i,l,e⟩ := high (a+n)
      refine ⟨i,by omega,?_⟩
      simp only [z,Nat.add_sub_cancel,decide_eq_true_eq]
      exact ⟨by omega,Fin.ext e⟩
  · rintro ⟨j,x,init,path,hits⟩
    choose p edges persist cap seen using path
    obtain ⟨a,_,hit⟩ := hits 0
    have active : ∀ i ≥ a, (x (i+1)).2.1 = true := by
      intro i l
      induction i,l using Nat.le_induction with
      | base => exact ((seen a).mp hit).1
      | succ i _ ih => exact persist (i+1) ih
    refine ⟨fun i => (x i).1,p,congrArg Prod.fst init,edges,j.val,((seen a).mp hit).2.2,
      ⟨a,fun i l => cap i (active i l)⟩,?_⟩
    intro b
    obtain ⟨i,l,e⟩ := hits b
    exact ⟨i,l,congrArg Fin.val ((seen i).mp e).2.1⟩

theorem parity_test [Fintype X] (start : X) (move : A → X → X → Fin (d+1) → Prop) :
    WordTest (ParityPath start move) :=
  test_congr (test_some (F := fun j => Buchi (start,false,false) (guessPeak move j)
    (fun x => x.2.2 = true)) (fun _ => buchi_test _ _ _))
    (fun w => (parity_buchi start move w).symm)

end Parity
