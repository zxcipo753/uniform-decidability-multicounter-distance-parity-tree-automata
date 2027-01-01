module
public import Parity.Rounds
public import Parity.RunEquivalence

@[expose] public section
namespace Parity

variable {X S Q O R I U Z : Type} {k d e n l h m W : ℕ}

abbrev PublicGame (X S Q O R I : Type) (d : ℕ) := Rounds X (Ann S Q O R I) Bool d

-- The monitor reads the public announcement and the chosen direction.
-- It has no access to private states, guesses or counter histories.
def Observes (G : PublicGame X S Q O R I e)
    (objective : Builder S Q O R I → (ℕ → Bool) → Prop) :=
  ∀ B δ (x : ℕ → X), x 0 = G.init →
    (∀ i, x (i+1) = (G.step (x i) (letters B δ i) (δ i)).1) →
    (objective B δ ↔ Wins (fun i => (G.step (x i) (letters B δ i) (δ i)).2.val))

def monitorMemory (G : PublicGame X S Q O R I e) (f : X → Ann S Q O R I → Bool) :
    List (Ann S Q O R I) → X
  | [] => G.init
  | a::u =>
    let x := monitorMemory G f u
    (G.step x a (f x a)).1

def inspectorTable (G : PublicGame X S Q O R I e) (f : X → Ann S Q O R I → Bool) :
    Inspector S Q O R I
  | [] => false
  | a::u => f (monitorMemory G f u) a

def builderTable (G : PublicGame X S Q O R I e) (f : X → Ann S Q O R I) :
    Generator (Ann S Q O R I) X :=
  ⟨G.init,f,fun x b => (G.step x (f x) b).1⟩

variable [Fintype X] {G : PublicGame X S Q O R I e}
  {objective : Builder S Q O R I → (ℕ → Bool) → Prop}

theorem inspector_wins {P : Plan X (Ann S Q O R I → Bool) (e+1)}
    (obs : Observes G objective) (hP : ValidPlan (exchange G) P)
    (B : Builder S Q O R I) (δ : ℕ → Bool) (play : follows B (inspectorTable G P.2.1) δ) :
    objective B δ := by
  let a := letters B δ
  let x := fun i => monitorMemory G P.2.1 (past a i)
  have move : ∀ i, δ i = P.2.1 (x i) (a i) := play
  have step : ∀ i, x (i+1) = (G.step (x i) (a i) (δ i)).1 := by
    intro i
    rw [move i]
    rfl
  have lose := plan_sound hP x (P.2.1 ∘ x) a rfl (fun _ => rfl) (fun i => by
    have z := step i
    rw [move i] at z
    exact z)
  apply (obs B δ x rfl step).mpr
  by_contra no
  apply lose
  have z := (wins_next (p := fun i => (G.step (x i) (a i) (δ i)).2.val) (d := e)
    (fun i => Nat.le_of_lt_succ (G.step _ _ _).2.isLt)).mpr no
  apply (wins_congr 0 _).mp z
  intro i _
  rw [move i]
  rfl

theorem builder_wins {P : Plan X (Ann S Q O R I) e}
    (obs : Observes G objective) (hP : ValidPlan G P) (δ : ℕ → Bool) :
    ¬ objective (unfoldTree (builderTable G P.2.1)) δ := by
  let F := builderTable G P.2.1
  let x := fun i => memory F (past δ i)
  let a := letters (unfoldTree F) δ
  have step : ∀ i, x (i+1) = (G.step (x i) (a i) (δ i)).1 := fun _ => rfl
  exact fun win => plan_sound hP x a δ rfl (fun _ => rfl) step
    ((obs _ _ x rfl step).mp win)

theorem public_determined (obs : Observes G objective) :
    (∃ σ, ∀ B δ, follows B σ δ → objective B δ) ∨
    (∃ B, ∀ δ, ¬ objective B δ) := by
  rcases solve_rounds G with ⟨P,hP⟩|⟨P,hP⟩
  · exact Or.inr ⟨_,builder_wins obs hP⟩
  · exact Or.inl ⟨_,inspector_wins obs hP⟩

def FixedMonitor (A : TreeAut S Q O R k d) (i : I) (n : ℕ) :=
  ∃ (X : Type) (_ : Fintype X) (e : ℕ) (G : PublicGame X S Q O R I e),
    Observes G (fun B δ => Success A i n (letters B δ) δ)

theorem fixed_game {A : TreeAut S Q O R k d} {i : I} (obs : FixedMonitor A i n) :
    J A i n ∨ ∃ B, Refutes A i n B := by
  obtain ⟨X,fin,_,G,hG⟩ := obs
  exact public_determined hG

theorem announcement_lower {A : TreeAut S Q O R k d} {i : I} (obs : FixedMonitor A i n)
    (win : Universal A n) : J A i n := by
  rcases fixed_game obs with ok|⟨B,g⟩
  · exact ok
  obtain ⟨δ,hδ⟩ := trace_runner (win (inputTree B)) i
  exact (g δ hδ).elim

theorem monitored_bounds [Nonempty R] {A : TreeAut S Q O R k d} {i : I}
    (monitors : ∀ j, FixedMonitor A i j)
    (extract : 0 < k → ∀ j t, ¬ P A t (responseCap k W d j) →
      ∃ F, ChainDefense A t F i j) :
    (∀ j, J A i j → Universal A (H k W d j)) ∧
    ((∃ b, Universal A b) ↔ ∃ j, J A i j) :=
  bounds_reduction (fun j => fixed_game (monitors j)) extract

theorem monitored_comparison {F : TreeAut S Q O R k d} {A : ND S Z U l h} {i : I}
    {B : ℕ → ℕ} (comp : ∀ j, Compression F i j (B j))
    (monitors : ∀ a j, ∃ (Y : Type) (_ : Fintype Y) (p : ℕ)
      (D : PublicGame Y (S × U) Q O R I p), Observes D (comparisonOutcome F A i a j)) :
    Dominates F A ↔ ∀ a, ∃ j, Jm F A i a j := by
  apply comparison_reduce comp
  intro a j
  obtain ⟨Y,fin,_,_,obs⟩ := monitors a j
  exact public_determined obs

end Parity
