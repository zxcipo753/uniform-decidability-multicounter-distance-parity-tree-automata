module
public import Parity.FactorTest

@[expose] public section
namespace Parity
open scoped Classical
variable {M : Type} [Monoid M] {test : Bool → M → Prop} {w : ℕ → FactorInput M}

abbrev GroupState (M : Type) := Option (Bool × M) × Bool

def running (s : GroupState M) (w : FactorInput M) :=
  s.1.getD (false,w.prefixValue)

def groupEdge (test : Bool → M → Prop) (w : FactorInput M) (x y : GroupState M) :=
  (x.1 = none ∧ y = (none,false)) ∨
    ((x.1 = none → w.beginHere) ∧ w.openStage ∧
      y.1 = some (updateFactor (running x w) w.factor (y.2 = true)) ∧
      (y.2 = true → (x.1 = none ∨ w.boundary) ∧ test (running x w).1 (running x w).2))

theorem group_run : Buchi (none,false) (groupEdge test) (fun x => x.2 = true) w ↔
    PartitionRun test w := by
  constructor
  · rintro ⟨x,init,step,often⟩
    have ex : ∃ i, (x (i+1)).1 ≠ none := by
      obtain ⟨i,_,e⟩ := often 0
      refine ⟨i,?_⟩
      rcases step i with ⟨_,u⟩|⟨_,_,u,_⟩
      · change (x (i+1)).2 = true at e
        rw [u] at e; contradiction
      · rw [u]; simp
    let b := Nat.find ex
    have initB : (x b).1 = none := by
      by_cases z : b = 0
      · rw [z,init]
      · by_contra ne
        exact Nat.find_min ex (by omega : b-1 < b)
          (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ b)])
    have used : ∀ i ≥ b, (x (i+1)).1 ≠ none := by
      intro i l
      induction i,l using Nat.le_induction with
      | base => exact Nat.find_spec ex
      | succ i _ ih =>
        rcases step (i+1) with g|⟨_,_,u,_⟩
        · exact (ih g.1).elim
        · rw [u]; simp
    have work := fun i l => (step i).resolve_left (fun h => used i l (by rw [h.2]))
    refine ⟨b,fun i => running (x i) (w i),fun i => (x (i+1)).2 = true,
      (work b le_rfl).1 initB,by simp [running,initB],often,?_⟩
    intro i l
    obtain ⟨_,g,eq,p⟩ := work i l
    refine ⟨g,?_,fun t => ⟨(p t).1.imp (fun h => ?_) id,(p t).2⟩⟩
    · change running (x (i+1)) (w (i+1)) = _
      unfold running
      rw [eq]; rfl
    · by_contra ne
      exact used (i-1) (by omega) (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ i)])
  · rintro ⟨b,s,cut,start,init,hits,step⟩
    let x := fun j => if j ≤ b then (none,false) else (some (s j),decide (cut (j-1)))
    have eq : ∀ i ≥ b, running (x i) (w i) = s i := by
      intro i l
      rcases l.eq_or_lt with rfl|lt
      · simp [running,x,init]
      · simp [running,x,lt.not_ge]
    refine ⟨x,by simp [x],?_,?_⟩
    · intro i
      by_cases before : i < b
      · exact Or.inl ⟨by simp [x,before.le],by simp [x,show i+1 ≤ b by omega]⟩
      have l := le_of_not_gt before
      have next : x (i+1) = (some (s (i+1)),decide (cut i)) := by
        simp [x,show ¬ i+1 ≤ b by omega]
      obtain ⟨g,k,r⟩ := step i l
      right
      rw [next,eq i l]
      simp only [decide_eq_true_eq]
      refine ⟨?_,g,congrArg some k,fun h => ⟨(r h).1.imp (fun z => ?_) id,(r h).2⟩⟩
      · intro u
        by_cases z : i = b
        · exact z.symm ▸ start
        · simp [x,show ¬ i ≤ b by omega] at u
      · simp [x,z]
    · intro a
      obtain ⟨i,l,t⟩ := hits (a+b)
      exact ⟨i,by omega,by simp [x,show ¬ i+1 ≤ b by omega,t]⟩

theorem pieces_test [Finite M] (test : Bool → M → Prop) : WordTest (Pieces test) := by
  let _ := Fintype.ofFinite M
  exact test_congr (buchi_test (none,false) (groupEdge test) (fun x => x.2 = true))
    (fun _ => group_run.trans pieces_iff)

end Parity
