module
public import Parity.RightTables
public import Parity.PublicGame

@[expose] public section
namespace Parity

abbrev RightCells (Z J U V : Type) := Z → J → U × (V → J)
abbrev Paired (S Q O R I Z U V J : Type) := Builder (S × RightCells Z J U V) Q O R I

variable {S Q O R I Z U V J : Type} {k d l e m n b : ℕ}
    {A : TreeAut S Q O R k d} {B : TreeAut S Z U V l e} {base : J} {i₀ : I}

def leftData (F : Paired S Q O R I Z U V J) : Builder S Q O R I :=
  fun v => ((F v).1.1,(F v).2)

def rightOK (B : TreeAut S Z U V l e) (base : J) (m : ℕ)
    (F : Paired S Q O R I Z U V J) (δ : ℕ → Bool) :=
  ∀ (x : ℕ → List Bool × Z × J) (a : ℕ → Symbol l e), x 0 = ([],B.start,base) →
    (∀ i, (x i).1 = past δ i) →
    (∀ i, rightStep B (baseFrame (inputTree (leftData F))) (fun v => (F v).1.2)
      (x i) (a i) (x (i+1))) →
    Wins (fun i => (a i).1.val) ∧ ∀ i j, countTrace a i j ≤ m

theorem every_trace (F : Paired S Q O R I Z U V J) :
    (∀ δ, rightOK B base m F δ) ↔
    safeTables B (inputTree (leftData F)) (fun v => (F v).1.2) base m := by
  constructor
  · intro ok x a init path
    have branches : ∀ i, ∃ dir, (x (i+1)).1 = dir :: (x i).1 := by
      intro i
      obtain ⟨_,e,_⟩ := path i
      exact ⟨_,e⟩
    choose δ h using branches
    refine ok δ x a init ?_ path
    intro i
    induction i with
    | zero => rw [init]; rfl
    | succ i ih => rw [h,ih,past]
  exact fun ok _ x a init _ path => ok x a init path

def pairedOutcome (A : TreeAut S Q O R k d) (B : TreeAut S Z U V l e)
    (i₀ : I) (base : J) (m n : ℕ) (F : Paired S Q O R I Z U V J) (δ : ℕ → Bool) :=
  rightOK B base m F δ → Success A i₀ n (letters (leftData F) δ) δ

def pairedWin (A : TreeAut S Q O R k d) (B : TreeAut S Z U V l e)
    (i₀ : I) (base : J) (m n : ℕ) :=
  ∃ σ, ∀ F δ, follows F σ δ → pairedOutcome A B i₀ base m n F δ

theorem paired_trace [Nonempty V] (ok : ∀ t, D B t m → D A t n) (i₀ : I) (base : J)
    (F : Paired S Q O R I Z U V J) : ∃ δ, pairedOutcome A B i₀ base m n F δ := by
  by_cases h : ∀ δ, rightOK B base m F δ
  · obtain ⟨δ,p⟩ := trace_runner (ok _ (table_strategy ((every_trace F).mp h))) i₀
    exact ⟨δ,fun _ => p⟩
  obtain ⟨δ,g⟩ := not_forall.mp h
  exact ⟨δ,fun a => (g a).elim⟩

theorem paired_upper [Nonempty V] (comp : Compression A i₀ n b)
    (enc : BVec l m → J) (dec : J → BVec l m) (inv : ∀ v, dec (enc v) = v)
    (win : pairedWin A B i₀ (enc (pack m 0)) m n) : ∀ t, D B t m → D A t b := by
  obtain ⟨σ,w⟩ := win
  intro t yes
  by_contra no
  obtain ⟨F,rfl,loss⟩ := comp t no
  obtain ⟨T,ok⟩ := fill_tables yes enc dec inv
  let C : Paired S Q O R I Z U V J := fun v => (((F v).1,T v),(F v).2)
  obtain ⟨δ,follow⟩ := compatible C σ
  exact loss δ (w C δ follow ((every_trace C).mpr ok δ))

theorem paired_sandwich [Nonempty V] {X : Type} [Fintype X] {p : ℕ}
    {G : PublicGame X (S × RightCells Z J U V) Q O R I p}
    (enc : BVec l m → J) (dec : J → BVec l m) (inv : ∀ v, dec (enc v) = v)
    (obs : Observes G (pairedOutcome A B i₀ (enc (pack m 0)) m n))
    (comp : Compression A i₀ n b) :
    ((∀ t, D B t m → D A t n) → pairedWin A B i₀ (enc (pack m 0)) m n) ∧
    (pairedWin A B i₀ (enc (pack m 0)) m n → ∀ t, D B t m → D A t b) := by
  refine ⟨fun ok => ?_,paired_upper comp enc dec inv⟩
  rcases public_determined obs with h|⟨F,deny⟩
  · exact h
  obtain ⟨δ,z⟩ := paired_trace ok i₀ (enc (pack m 0)) F
  exact (deny δ z).elim

end Parity
