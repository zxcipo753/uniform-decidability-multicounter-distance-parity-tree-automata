module
public import Parity.AllTraces

@[expose] public section
namespace Parity
open scoped Classical
variable {A S Q C Z U V J X : Type} {r m k d n : ℕ}
    {G : LeftGame A S Q C r m} {B : TreeAut S Z U V k d} {j₀ : J}
    [DecidableEq (Letter Q C r)]

-- Extra cells transfer every route back to the original block.
theorem add_copies [Fintype J] (win : startsFirst (extendedGoal G B j₀ (capGoal G n))) :
    cappedBuilder G B n := by
  obtain ⟨F,h⟩ := win
  let get : J ⊕ BVec k n → J := Sum.elim id (fun _ => j₀)
  let table := fun l z j =>
    let c := (F l).2 z (get j)
    (c.1,fun v => (Sum.inl (c.2 v) : J ⊕ BVec k n))
  refine ⟨J ⊕ BVec k n,inferInstance,.inl j₀,?_,fun l => ((F l).1,table l),?_⟩
  · simp [BVec]
  intro u legal
  refine ⟨(h u legal).1,fun a run => (h u legal).2 a ?_⟩
  obtain ⟨x,start,path⟩ := run
  refine ⟨fun i => ((x i).1,get (x i).2),by dsimp only; rw [start]; rfl,?_⟩
  intro i
  obtain ⟨v,dir,q,slot,act⟩ := path i
  exact ⟨v,dir,q,congrArg get slot,act⟩

abbrev JointVertex (X Z J Q C : Type) (r m : ℕ) :=
  (X × Device (Letter Q C r) m) × Z × J

variable (G : LeftGame A S Q C r m) (B : TreeAut S Z U V k d)
    (step : X → Reaction Q C r m → X) (out : X → A × RightCells Z J U V)

def strategyEdge (x : JointVertex X Z J Q C r m) (a : Symbol k d)
    (y : JointVertex X Z J Q C r m) :=
  ∃ u : Reaction Q C r m,
    y.1.1 = step x.1.1 u ∧ y.1.2 = advanceDevice x.1.2 u.2 ∧
    entryOK G.order (G.letter (out x.1.1).1 u.1) x.1.2 u.2 ∧
    matching B (G.label (out x.1.1).1) (out x.1.1).2 u.1 x.2 a y.2

variable {G B step out} {start : X}

theorem replay_reactions (win : ∀ u, extendedGoal G B j₀ (freeGoal G)
      (fun i => (out (wordScan start step u i),u i)))
    (x : ℕ → JointVertex X Z J Q C r m) (a : ℕ → Symbol k d)
    (init : x 0 = ((start,fun _ => testsFor []),B.start,j₀))
    (path : ∀ i, strategyEdge G B step out (x i) (a i) (x (i+1))) : balanced a := by
  choose u st upd legal trace using path
  have mem : ∀ i, wordScan start step u i = (x i).1.1 := by
    intro i
    induction i with
    | zero => rw [init]; rfl
    | succ i ih => rw [wordScan,ih,st]
  have dev : ∀ i, deviceAt (Prod.snd ∘ u) i = (x i).1.2 := by
    intro i
    induction i with
    | zero => rw [init]; rfl
    | succ i ih =>
      change advanceDevice (deviceAt (Prod.snd ∘ u) i) _ = _
      rw [ih,upd]; rfl
  have ok : legalReactions G (fun i => (out (wordScan start step u i),u i)) := by
    intro i
    change entryOK G.order (G.letter (out (wordScan start step u i)).1 (u i).1)
      (deviceAt (Prod.snd ∘ u) i) (u i).2
    rw [mem,dev]; exact legal i
  apply (win u ok).2 a _ |>.1
  refine ⟨fun i => (x i).2,congrArg Prod.snd init,?_⟩
  intro i
  dsimp only; rw [mem]; exact trace i

theorem finite_cap [Fintype X] [Fintype Z] [Fintype J] [Fintype (Device (Letter Q C r) m)]
    (win : ∀ u, extendedGoal G B j₀ (freeGoal G)
      (fun i => (out (wordScan start step u i),u i))) :
    startsFirst (extendedGoal G B j₀
      (capGoal G (Fintype.card (JointVertex X Z J Q C r m)))) := by
  refine ⟨out ∘ storeInput start step,fun u => ?_⟩
  simp only [Function.comp_apply,history_scan]
  intro legal
  refine ⟨(win u legal).1,fun a run fair => ⟨((win u legal).2 a run).2 fair,?_⟩⟩
  obtain ⟨y,init,trace⟩ := run
  let x := fun i => ((wordScan start step u i,deviceAt (Prod.snd ∘ u) i),y i)
  have initialEq : x 0 = ((start,fun _ => testsFor []),B.start,j₀) := Prod.ext rfl init
  have path : ∀ i, strategyEdge G B step out (x i) (a i) (x (i+1)) :=
    fun i => ⟨u i,rfl,rfl,legal i,trace i⟩
  intro i j
  have law : Streett (strategyEdge G B step out) (x 0)
      (fun b => b.2 j = 1) (fun b => b.2 j = 2) :=
    fun t w root edges => replay_reactions win t w (root.trans initialEq) edges j
  exact finite_streett_cap (z := fun i => countTrace a i j) (fun b : Symbol k d => b.2 j)
    law path rfl (fun _ => rfl) i

variable [Fintype Z] [Fintype Q] [Fintype C]

theorem free_to_capped (win : qualitativeBuilder G B) : ∃ n, cappedBuilder G B n := by
  let _ : Finite (Letter Q C r) := Finite.of_equiv _ (bitEquiv Q (Label C r))
  let _ := finite_device (M := Letter Q C r) m
  let _ := Fintype.ofFinite (Device (Letter Q C r) m)
  obtain ⟨Y,_,z,f,o,h⟩ := first_finite (extended_test G B (none : RightSlots m k d)
    (freeGoal G) (free_test G k d)) (builder_disjoint win)
  exact ⟨_,add_copies (finite_cap h)⟩

theorem right_equivalence (G : LeftGame A S Q C r m) (B : TreeAut S Z U V k d)
    (pad : Padded B) :
    qualitativeBuilder G B ↔ ∃ n, cappedBuilder G B n :=
  ⟨free_to_capped,fun ⟨_,w⟩ => capped_to_free pad w⟩

end Parity
