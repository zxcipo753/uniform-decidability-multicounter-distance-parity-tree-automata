module
public import Parity.RelativeBounds

@[expose] public section
namespace Parity
open scoped Classical
variable {S W Q O R I Z J U V C : Type} {k d l e n b m r : ℕ}
   [Fintype Z] [DecidableEq Z] [Fintype V] [Fintype J] [DecidableEq J]
   [Fintype Q] [Fintype C] [DecidableEq (Letter Q C r)]

def duplex (G : LeftGame W S Q C r m) (w : Double W Z J U V) :=
  G.letter w.1.1 w.2

omit [Fintype Q] [Fintype C] in
theorem summary_dual (G : LeftGame W S Q C r m) (B : TreeAut S Z U V l e)
    (j : J) (b : ℕ) (w : ℕ → JointMove W Z J U V Q C r m) :
    ¬ extendedGoal G B j (capGoal G b) w ↔
      SummaryGame G.order G.start (duplex G) (reads (guardMachine G.label B j b)) w := by
  let T := guarded G.label B j b (original ∘ w)
  let cut := reportCut G.start (stableNumber G.order)
    (transmit (fun _ => testsFor []) advanceDevice reportOf (jointRows w))
  have eq : (∀ a, followsRight G B j w a → capGoal G b a (fun i => (w i).2.2.1)) ↔
      (fairPublic G w → T) :=
    ⟨fun h f a t => h a t f,fun h a t f => h f a t⟩
  unfold extendedGoal
  rw [eq]
  unfold SummaryGame
  dsimp only
  rw [guard_correct]
  constructor
  · intro bad
    have leg : legalReactions G w := by_contra fun no => bad (fun l => (no l).elim)
    have fair : fairPublic G w := by_contra fun no =>
      bad (fun _ => ⟨fun f => (no f).elim,fun f => (no f).elim⟩)
    exact ⟨fun t => (leg t).1,fun t => (leg t).2,fair,fun ok => by_contra fun miss =>
      bad (fun _ => ⟨fun _ => miss,fun _ => ok⟩)⟩
  rintro ⟨a,v,f,h⟩ g
  obtain ⟨no,ok⟩ := g (fun t => ⟨a t,v t⟩)
  exact no f (h (ok f))

theorem eliminate_left (G : LeftGame W S Q C r m) (B : TreeAut S Z U V l e)
    (j : J) (b : ℕ) (pos : ∀ w b x y a, (G.letter w b).edge x y a → 0 < a.1.val) :
    startsFirst (extendedGoal G B j (capGoal G b)) ↔
      ¬ ∃ n, Reactive (Target G.start (duplex G) (reads (guardMachine G.label B j b)) n) := by
  let H : Machine (Double W Z J U V) := guardMachine G.label B j b
  have t : WordTest (reads H) := ⟨_,_,H.fx,H.fy,H.start,H.step,H.out,
    fun s => H.accept s = true,fun _ => Iff.rfl⟩
  have eq := summary_dual G B j b
  have reg : WordTest (extendedGoal G B j (capGoal G b)) :=
    test_congr (test_negative (summary_test G.order G.start (duplex G) t))
      (fun w => (not_congr (eq w).symm).trans not_not)
  rw [first_determined reg,reactive_congr eq,
    (conditional_game G.order G.start (duplex G) t (fun _ => pos _ _)).1]

variable [Nonempty R] [Nonempty V] [Fintype I]

def leftOf (A : TreeAut S Q O R k d) (i : I)
    (L : ClassList (Letter (Q × I) (Fin k) (d+1)) m) :
    LeftGame (Ann S Q O R I) S (Q × I) (Fin k) (d+1) m :=
  ⟨Prod.fst,privateLetter A,L,(A.start,i)⟩

theorem fixed_right (A : TreeAut S Q O R k d) (B : TreeAut S Z U V l e)
    (L : ClassList (Letter (Q × Slots Q k d) (Fin k) (d+1)) m) (b : ℕ) :
    cappedBuilder (leftOf A (rootSlot A) L) B b ↔ ¬ ∃ n, ∀ t, D B t b → D A t n := by
  let G := leftOf A (rootSlot A) L
  have pos : ∀ w b x y a, (G.letter w b).edge x y a → 0 < a.1.val :=
    fun w b => tree_positive A (w,b)
  constructor
  · rintro ⟨J,f,j,_,win⟩ ⟨n,h⟩
    exact (eliminate_left G B j b pos).mp win ⟨n,inclusion_lower (rootSlot A) j h⟩
  intro no
  let j := pack (k := l) b 0
  refine ⟨BVec l b,inferInstance,j,by simp [BVec],(eliminate_left G B j b pos).mpr ?_⟩
  rintro ⟨n,w⟩
  exact no ⟨_,inclusion_upper (uniform_compression A (rootSlot A) n)
    id id (fun _ => rfl) rfl (show Reactive (comparisonTarget A B (rootSlot A) j n b) from w)⟩

theorem compare_game (A : TreeAut S Q O R k d) (B : TreeAut S Z U V l e)
    (L : ClassList (Letter (Q × Slots Q k d) (Fin k) (d+1)) m) (pad : Padded B) :
    qualitativeBuilder (leftOf A (rootSlot A) L) B ↔ ¬ PreorderOnTrees A B := by
  rw [right_equivalence _ _ pad,alternating_sublevels,not_forall]
  exact exists_congr fun b => fixed_right A B L b

end Parity
