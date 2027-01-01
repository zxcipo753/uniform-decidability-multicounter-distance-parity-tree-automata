module
public import Parity.Green

@[expose] public section
namespace Parity
open scoped Classical
variable {X : Type} [Fintype X] {w : ℕ → Flow X} {s : ℕ}

noncomputable def branchFlow (j : Fin (Fintype.card X)) (w : ℕ → Flow X) :=
  transmit (unused X) advanceAge (childFlow j) w

theorem child_continuous (h : ContinuousFlow w) (j : Fin (Fintype.card X)) :
    ContinuousFlow (branchFlow j w) := by
  refine ⟨fun i x => and_congr (h.1 i x) Iff.rfl,?_⟩
  rintro i live y ⟨dst,eq⟩
  have k : senior (ages w i) (w i) y = j.val :=
    by_contra (fun ne => live (Or.inr ⟨y,dst,eq,ne⟩))
  obtain ⟨x,g,e,a⟩ := senior_from (k.trans_lt j.isLt)
  exact ⟨x,⟨g,a.trans k⟩,e⟩

def WidthAtMost (w : ℕ → Flow X) (s : ℕ) :=
  ∀ i, (Finset.univ.filter (w i).dst).card ≤ s

theorem child_smaller (width : WidthAtMost w (s+1)) (j : Fin (Fintype.card X)) :
    WidthAtMost (branchFlow j w) s := by
  intro i
  let U := Finset.univ.filter (w i).dst
  let V := Finset.univ.filter (branchFlow j w i).dst
  by_cases empty : V = ∅
  · exact (show V.card ≤ s by simp [empty])
  have sub : V ⊆ U := fun y a =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp a).2.1⟩
  have strict : V ⊂ U := by
    refine ⟨sub,fun reverse => ?_⟩
    obtain ⟨y,g⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    have info : ∀ x ∈ V, ¬ green (ages w i) (w i) ∧ assigned (ages w i) (w i) x := by
      intro x a
      have eq : (advanceAge (ages w i) (w i) x).val = j.val := (Finset.mem_filter.mp a).2.2
      have h := (age_info (eq.trans_lt j.isLt)).1
      exact ⟨h.2.1,h.2.2.2⟩
    exact (info y g).1 ⟨⟨y,(Finset.mem_filter.mp (sub g)).2⟩,fun x h =>
      (info x (reverse (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))).2⟩
  exact Nat.le_of_lt_succ ((Finset.card_lt_card strict).trans_le (width i))

theorem descend_run (h : ContinuousFlow w) (last : Lasting w) (run : HasTail w)
    (no : ¬ Flashes w) : ∃ j, Lasting (branchFlow j w) ∧ HasTail (branchFlow j w) := by
  obtain ⟨a,active⟩ := no_often last
  obtain ⟨b,quiet⟩ := no_often no
  obtain ⟨x,c,path,hit⟩ := run
  let v := fun i => (ages w i (x i)).val
  have advance : ∀ i ≥ a+b+c, assigned (ages w i) (w i) (x (i+1)) →
      v (i+1) ≤ v i ∧ v (i+1) < Fintype.card X := by
    intro i l g
    have z := assigned_age (active i (by omega)) (quiet i (by omega))
      ((h.1 i _).mpr (path (i+1) (by omega)).1) g
    have k := path i (by omega)
    exact ⟨z.1.trans (senior_le k.1 k.2),z.2⟩
  obtain ⟨u,lo,good⟩ := hit (a+b+c)
  have lt : ∀ i ≥ u+1, v i < Fintype.card X := by
    intro i l
    induction i,l using Nat.le_induction with
    | base => exact (advance u lo (Or.inr good)).2
    | succ i l ih =>
      have p := path i (by omega)
      exact (advance i (by omega) (Or.inl ((senior_le p.1 p.2).trans_lt ih))).2
  have le : ∀ i ≥ u+1, v (i+1) ≤ v i := by
    intro i l
    have p := path i (by omega)
    exact (advance i (by omega) (Or.inl ((senior_le p.1 p.2).trans_lt (lt i l)))).1
  obtain ⟨d,stable⟩ := constant_tail (fun i => v (u+1+i)) (fun i => le (u+1+i) (Nat.le_add_right _ _))
  let j : Fin (Fintype.card X) := ⟨v (u+1+d),lt _ (by omega)⟩
  have eq : ∀ i ≥ u+1+d, v i = j.val := by
    intro i l
    simpa only [show u+1+(d+(i-(u+1+d))) = i by omega] using stable (i-(u+1+d))
  refine ⟨j,?_,x,u+1+d,fun i l => ⟨⟨(path i (by omega)).1,eq i l⟩,
    (path i (by omega)).2⟩,hit⟩
  intro often
  obtain ⟨i,l,cut⟩ := often (u+1+d)
  have p := path i (by omega)
  exact age_stable (a := ages w i) (active i (by omega)) p.1 p.2 (eq i l)
    (eq (i+1) (by omega)) cut

theorem flow_recursion (h : ContinuousFlow w) :
    (Lasting w ∧ HasTail w) ↔
    Lasting w ∧ (Flashes w ∨ ∃ j, Lasting (branchFlow j w) ∧ HasTail (branchFlow j w)) := by
  constructor
  · rintro ⟨live,path⟩
    exact ⟨live,or_iff_not_imp_left.mpr (descend_run h live path)⟩
  · rintro ⟨live,green|⟨_,_,x,a,path,hits⟩⟩
    · exact ⟨live,green_tail h live green⟩
    · exact ⟨live,x,a,fun i l => ⟨(path i l).1.1,(path i l).2⟩,hits⟩

theorem flow_detector (X : Type) [Fintype X] (s : ℕ) :
    ∃ P, WordTest (A := Flow X) P ∧ ∀ w, ContinuousFlow w → WidthAtMost w s →
      (P w ↔ Lasting w ∧ HasTail w) := by
  induction s with
  | zero =>
    refine ⟨_,test_empty _,fun w h width => iff_of_false id ?_⟩
    rintro ⟨_,x,a,path,_⟩
    have u := (h.1 a _).mpr (path (a+1) (by omega)).1
    exact (width a).not_gt (Finset.card_pos.mpr ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,u⟩⟩)
  | succ s ih =>
    obtain ⟨P,test,ok⟩ := ih
    have sub : WordTest (fun w => ∃ j, P (branchFlow j w)) :=
      test_some (F := fun j w => P (branchFlow j w))
        (fun j => test_preimage (unused X) advanceAge (childFlow j) test)
    have hit : WordTest (Flashes (X := X)) := often_test (unused X) advanceAge green
    have cuts : WordTest (fun w : ℕ → Flow X => Often (fun i => (w i).cut)) :=
      often_test () (fun _ _ => ()) (fun _ (x : Flow X) => x.cut)
    refine ⟨_,test_pair cuts (test_pair hit sub Or) (fun a b => ¬ a ∧ b),?_⟩
    intro w h width
    rw [flow_recursion h]
    exact and_congr Iff.rfl (or_congr Iff.rfl
      (exists_congr fun j => ok _ (child_continuous h j) (child_smaller width j)))

end Parity
