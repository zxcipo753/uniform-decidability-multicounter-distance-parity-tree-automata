module
public import Parity.ExtendedGame

@[expose] public section
namespace Parity
open scoped Classical

variable {A S Q C Z U V J D E H R Y : Type} {r m k d : ℕ}

theorem test_negative {P : (ℕ → H) → Prop} (h : WordTest P) :
    WordTest (fun w => ¬ P w) := by
  obtain ⟨X,B,_,_,x,f,o,t,e⟩ := h
  exact ⟨X,B,inferInstance,inferInstance,x,f,o,fun s => ¬ t s,fun w => not_congr (e w)⟩

theorem all_paths_test [Fintype Y] (start : Y) (edge : H → Y → D → Y → Prop)
    (event : H → E) {P : (ℕ → D × E) → Prop} (test : WordTest P) :
    WordTest (fun w => ∀ a : ℕ → D, (∃ y : ℕ → Y, y 0 = start ∧
      ∀ i, edge (w i) (y i) (a i) (y (i+1))) → P (fun i => (a i,event (w i)))) := by
  obtain ⟨X,_,p,G,readout⟩ := test_parity (test_negative test)
  let move := fun (b : H) (x y : Y × X) (j : Fin (p+1)) =>
    ∃ a, edge b x.1 a y.1 ∧ G.step x.2 a (event b) = (y.2,j)
  apply test_congr (test_negative (parity_test (start,G.init) move))
  intro w
  constructor
  · rintro no a ⟨y,h,steps⟩
    by_contra bad
    let x : ℕ → X := Nat.rec G.init (fun i s => (G.step s (a i) (event (w i))).1)
    exact no ⟨fun i => (y i,x i),fun i => (G.step (x i) (a i) (event (w i))).2,
      Prod.ext h rfl,fun i => ⟨a i,steps i,rfl⟩,
      (readout a (event ∘ w) x rfl (fun _ => rfl)).mp bad⟩
  rintro ok ⟨x,u,init,legal,win⟩
  choose a step e using legal
  have run := readout a (event ∘ w) (Prod.snd ∘ x) (congrArg Prod.snd init)
    (fun i => (congrArg Prod.fst (e i)).symm)
  have even := (wins_congr (p := fun i => (u i).val) (q := fun i =>
      (G.step (x i).2 (a i) (event (w i))).2.val) 0
      (fun i _ => by rw [e])).mp win
  exact run.mpr even (ok a ⟨Prod.fst ∘ x,congrArg Prod.fst init,step⟩)

theorem builder_disjoint {P : (ℕ → D × E) → Prop} (h : startsFirst P) :
    ¬ Reactive (fun w => ¬ P w) := by
  rintro ⟨f,hf⟩
  obtain ⟨g,hg⟩ := h
  let next := fun s : List D × List E => (g s.2::s.1,f s.1 (g s.2)::s.2)
  let s : ℕ → List D × List E := Nat.rec ([],[]) (fun _ => next)
  let a := fun i => g (s i).2
  let b := fun i => f (s i).1 (a i)
  have eq : ∀ i, past a i = (s i).1 ∧ past b i = (s i).2 := by
    intro i
    induction i with
    | zero => exact ⟨rfl,rfl⟩
    | succ i ih => rw [past,past,ih.1,ih.2]; exact ⟨rfl,rfl⟩
  have v := hg b
  simp only [fun i => (eq i).2] at v
  apply hf a
  simp only [answer,fun i => (eq i).1]
  exact v

theorem first_finite {P : (ℕ → D × E) → Prop} (test : WordTest P)
    (deny : ¬ Reactive (fun w => ¬ P w)) :
    ∃ (X : Type) (_ : Fintype X) (start : X) (step : X → E → X) (out : X → D),
      ∀ u, P (fun i => (out (wordScan start step u i),u i)) := by
  obtain ⟨X,_,d,G,readout⟩ := test_parity (test_negative test)
  obtain ⟨p,hp⟩ := (solve_rounds G).resolve_right
    (mt (plan_iff (G := G) (P := fun w => ¬ P w) readout).mpr deny)
  let step := fun x b => (G.step x (p.2.1 x) b).1
  refine ⟨X,inferInstance,G.init,step,p.2.1,fun u => ?_⟩
  let x := wordScan G.init step u
  exact by_contra fun no => plan_sound hp x (p.2.1 ∘ x) u rfl (fun _ => rfl) (fun _ => rfl)
    ((readout _ _ x rfl (fun _ => rfl)).mp no)

theorem first_determined {P : (ℕ → D × E) → Prop} (test : WordTest P) :
    startsFirst P ↔ ¬ Reactive (fun w => ¬ P w) := by
  refine ⟨builder_disjoint,fun deny => ?_⟩
  obtain ⟨_,_,z,f,o,win⟩ := first_finite test deny
  refine ⟨o ∘ storeInput z f,fun u => ?_⟩
  simp only [Function.comp_apply,history_scan]
  exact win u

variable [DecidableEq (Letter Q C r)] [Fintype Q] [Fintype C] [Fintype Z] [Fintype J]

theorem extended_test (G : LeftGame A S Q C r m) (B : TreeAut S Z U V k d) (j : J)
    (P : (ℕ → Symbol k d) → (ℕ → Fin m) → Prop)
    (test : WordTest (fun w : ℕ → Symbol k d × Fin m => P (Prod.fst ∘ w) (Prod.snd ∘ w))) :
    WordTest (extendedGoal G B j P) := by
  let _ : Finite (Letter Q C r) := Finite.of_equiv _ (bitEquiv Q (Label C r))
  let _ := finite_device (M := Letter Q C r) m
  let _ := Fintype.ofFinite (Device (Letter Q C r) m)
  let W := JointMove A Z J U V Q C r m
  let row := fun w : W => w.2.2
  have legal : WordTest (fun w : ℕ → W => legalReactions G w) := by
    have h := test_preimage (fun _ => testsFor []) (fun s w => advanceDevice s (row w))
      (fun s w => (s,w)) (always_test (fun z =>
        entryOK G.order (G.letter z.2.1.1 z.2.2.1) z.1 (row z.2)))
    apply test_congr h
    intro w
    have eq : ∀ i, wordScan (fun _ => testsFor []) (fun s w => advanceDevice s (row w)) w i =
        deviceAt (jointRows w) i := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih => rw [wordScan,ih]; rfl
    unfold transmit
    simp only [eq]
    rfl
  have safe : WordTest (fun w : ℕ → W => noPublicCut G w) :=
    test_map row (test_preimage (fun _ => testsFor []) advanceDevice reportOf
      (test_pair (report_fair_test (stableNumber G.order) (Letter Q C r) m)
        (report_cut_test G.start (stableNumber G.order) r m) (fun f c => f → ¬c)))
  have traces := all_paths_test (B.start,j)
    (fun w : W => matching B (G.label w.1.1) w.1.2 w.2.1) (fun w => w.2.2.1) test
  exact test_pair legal (test_pair safe traces And) (fun p q => p → q)

omit [DecidableEq (Letter Q C r)] [Fintype Q] [Fintype C] [Fintype Z] [Fintype J] in
theorem free_test (G : LeftGame A S Q C r m) (k d : ℕ) :
    WordTest (fun w : ℕ → Symbol k d × Fin m => freeGoal G (Prod.fst ∘ w) (Prod.snd ∘ w)) :=
  ⟨Unit,Joint (Fin m) k d,inferInstance,inferInstance,(),fun _ _ => (),fun _ a => a,
    rightTest (stableNumber G.order) m Fin.val,fun w =>
      (joint_test (Prod.fst ∘ w) (Prod.snd ∘ w)).symm⟩

end Parity
