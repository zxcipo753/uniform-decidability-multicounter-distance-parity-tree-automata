module
public import Parity.ReactionFrame
public import Parity.AlternatingGame

@[expose] public section
namespace Parity

structure LeftGame (A S Q C : Type) (r m : ℕ) where
  label : A → S
  letter : A → Bool → Letter Q C r
  order : ClassList (Letter Q C r) m
  start : Q

abbrev JointMove (A Z J U V Q C : Type) (r m : ℕ) :=
  (A × RightCells Z J U V) × Reaction Q C r m

variable {A S Q C Z U V J : Type} {r m k d : ℕ}
  {G : LeftGame A S Q C r m} {B : TreeAut S Z U V k d} {j₀ : J}

def matching (B : TreeAut S Z U V k d) (s : S) (T : RightCells Z J U V) (b : Bool)
    (x : Z × J) (a : Symbol k d) (y : Z × J) :=
  let c := T x.1 x.2
  ∃ v, let e := B.next s x.1 c.1 v
       b = e.1 ∧ y.1 = e.2.1 ∧ y.2 = c.2 v ∧ a = e.2.2

def followsRight (G : LeftGame A S Q C r m) (B : TreeAut S Z U V k d) (j₀ : J)
    (w : ℕ → JointMove A Z J U V Q C r m) (a : ℕ → Symbol k d) :=
  ∃ x : ℕ → Z × J, x 0 = (B.start,j₀) ∧ ∀ i,
    matching B (G.label (w i).1.1) (w i).1.2 (w i).2.1 (x i) (a i) (x (i+1))

def jointRows (w : ℕ → JointMove A Z J U V Q C r m) := fun i => (w i).2.2
def fairPublic (G : LeftGame A S Q C r m) (w : ℕ → JointMove A Z J U V Q C r m) :=
  StageFair (depthAt (jointRows w)) (stableNumber G.order) m

variable [DecidableEq (Letter Q C r)]

def legalReactions (G : LeftGame A S Q C r m) (w : ℕ → JointMove A Z J U V Q C r m) :=
  ∀ i, entryOK G.order (G.letter (w i).1.1 (w i).2.1)
    (deviceAt (jointRows w) i) (jointRows w i)

def noPublicCut (G : LeftGame A S Q C r m) (w : ℕ → JointMove A Z J U V Q C r m) :=
  fairPublic G w → ¬ reportCut G.start (stableNumber G.order)
    (transmit (fun _ => testsFor []) advanceDevice reportOf (jointRows w))

def extendedGoal (G : LeftGame A S Q C r m) (B : TreeAut S Z U V k d) (j₀ : J)
    (P : (ℕ → Symbol k d) → (ℕ → Fin m) → Prop)
    (w : ℕ → JointMove A Z J U V Q C r m) :=
  legalReactions G w → noPublicCut G w ∧
    ∀ a, followsRight G B j₀ w a → P a (fun i => (w i).2.2.1)

def startsFirst {D E : Type} (P : (ℕ → D × E) → Prop) :=
  ∃ F : List E → D, ∀ u, P (fun i => (F (past u i),u i))

def traceFair (G : LeftGame A S Q C r m) (v : ℕ → Fin m) :=
  StageFair (Fin.val ∘ v) (stableNumber G.order) m

def capGoal (G : LeftGame A S Q C r m) (n : ℕ) (a : ℕ → Symbol k d) (v : ℕ → Fin m) :=
  traceFair G v → Wins (fun i => (a i).1.val) ∧ ∀ i j, countTrace a i j ≤ n

def freeGoal (G : LeftGame A S Q C r m) (a : ℕ → Symbol k d) (v : ℕ → Fin m) :=
  JointOK a v (stableNumber G.order) m Fin.val

abbrev RightSlots (m k d : ℕ) := Delayed (Recent (Joint (Fin m) k d)) k d

def qualitativeBuilder (G : LeftGame A S Q C r m) (B : TreeAut S Z U V k d) :=
  startsFirst (extendedGoal G B (none : RightSlots m k d) (freeGoal G))

def cappedBuilder (G : LeftGame A S Q C r m) (B : TreeAut S Z U V k d) (n : ℕ) :=
  ∃ (J : Type) (_ : Fintype J) (j : J), (n+1)^k ≤ Fintype.card J ∧
    startsFirst (extendedGoal G B j (capGoal G n))

def repliesAt (f : PublicTree A Q C r m) (T : Offers (History Q C r m) Z J U V)
    (u : ℕ → Reaction Q C r m) : ℕ → JointMove A Z J U V Q C r m :=
  fun i => ((f (past u i),T (past u i)),u i)

variable {f : PublicTree A Q C r m} {T : Offers (History Q C r m) Z J U V}

theorem to_frame {u : ℕ → Reaction Q C r m} {a : ℕ → Symbol k d}
    (legal : validPublic G.order G.letter f u) (h : followsRight G B j₀ (repliesAt f T u) a) :
    ∃ x : ℕ → History Q C r m × Z × J, x 0 = ([],B.start,j₀) ∧ (∀ i, (x i).1 = past u i) ∧
      ∀ i, rightStep B (reactionFrame G.order G.label G.letter f) T (x i) (a i) (x (i+1)) := by
  obtain ⟨x,start,path⟩ := h
  refine ⟨fun i => (past u i,x i),Prod.ext rfl start,fun _ => rfl,?_⟩
  intro i
  obtain ⟨v,dir,eq⟩ := path i
  refine ⟨v,?_,eq⟩
  have h := reaction_child (label := G.label) legal i
  change (u i).1 = (B.next _ _ _ v).1 at dir
  rw [dir] at h
  exact h

theorem from_frame {x : ℕ → History Q C r m × Z × J} {a : ℕ → Symbol k d}
    (init : x 0 = ([],B.start,j₀))
    (path : ∀ i, rightStep B (reactionFrame G.order G.label G.letter f) T
      (x i) (a i) (x (i+1))) :
    ∃ u, (∀ i, (x i).1 = past u i) ∧ validPublic G.order G.letter f u ∧
      followsRight G B j₀ (repliesAt f T u) a := by
  choose v child eq using path
  let b := fun i => (B.next (G.label (f (x i).1)) (x i).2.1
    (T (x i).1 (x i).2.1 (x i).2.2).1 (v i)).1
  obtain ⟨u,h,dir,ok⟩ := reaction_path (x := fun i => (x i).1) (b := b)
    (congrArg Prod.fst init) child
  have same : ∀ i, (x i).1 = past u i := congrFun h
  refine ⟨u,same,ok,fun i => (x i).2,congrArg Prod.snd init,?_⟩
  intro i
  simp only [repliesAt,← same]
  exact ⟨v i,dir i,eq i⟩

theorem capped_to_free [Fintype Q] [Fintype C] (pad : Padded B) {n : ℕ}
    (win : cappedBuilder G B n) : qualitativeBuilder G B := by
  obtain ⟨J,_,j,_,F,h⟩ := win
  let f := Prod.fst ∘ F
  let T := Prod.snd ∘ F
  let R := reactionFrame G.order G.label G.letter f
  have safe : onFair B R T j (stableNumber G.order) m Fin.val n := by
    intro x a init path fair
    obtain ⟨u,e,legal,run⟩ := from_frame (G := G) init path
    apply (h u legal).2 a run
    have ev : (fun i => R.event (x (i+1)).1) = fun i => (u i).2.1 := by
      funext i; rw [e]; rfl
    change StageFair (Fin.val ∘ (fun i => R.event (x (i+1)).1)) _ _ at fair
    rw [ev] at fair
    exact fair
  obtain ⟨T',good⟩ := cap_to_qualitative pad (public_extension G.label G.letter f) safe
  refine ⟨fun l => (f l,T' l),fun u legal => ⟨(h u legal).1,?_⟩⟩
  intro a run
  obtain ⟨x,init,e,path⟩ := to_frame (G := G) (f := f) (T := T') legal run
  have g := good x a init path
  have ev : (fun i => R.event (x (i+1)).1) = fun i => (u i).2.1 := by
    funext i; rw [e]; rfl
  change JointOK a (fun i => R.event (x (i+1)).1) _ _ _ at g
  rw [ev] at g
  exact g

end Parity
