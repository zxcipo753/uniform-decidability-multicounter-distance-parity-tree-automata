module
public import Parity.Announcement

@[expose] public section
namespace Parity

-- A choice made once at a node determines both child transitions.
structure ND (S P U : Type) (l h : ℕ) where
  init : P
  transition : S → P → U → Bool → P × Fin (h+1) × (Fin l → Fin 3)

variable {S Q O R I Z U : Type} {k d n m l h : ℕ}
  {A : TreeAut S Q O R k d} {G : ND S Z U l h} {i₀ : I}

def candidate (G : ND S Z U l h) (t : Tree S) (u : Tree U) : List Bool → Z × Values l
  | [] => (G.init,0)
  | b::v =>
    let c := candidate G t u v
    let e := G.transition (t v) c.1 (u v) b
    (e.1,vector e.2.2 c.2)

def BranchOK (G : ND S Z U l h) (m : ℕ) (t : Tree S) (u : Tree U) (δ : ℕ → Bool) :=
  (∀ j a, (candidate G t u (past δ j)).2 a ≤ m) ∧
  Wins (fun j => let v := past δ j
                 (G.transition (t v) (candidate G t u v).1 (u v) (δ j)).2.1.val)

def NDaccept (G : ND S Z U l h) (t : Tree S) (m : ℕ) :=
  ∃ u, ∀ δ, BranchOK G m t u δ

def Restricted (A : TreeAut S Q O R k d) (G : ND S Z U l h) (m n : ℕ) :=
  ∀ t, NDaccept G t m → D A t n

def Dominates (A : TreeAut S Q O R k d) (G : ND S Z U l h) :=
  ∀ L : Tree S → Prop, (∃ m, ∀ t, L t → NDaccept G t m) → ∃ n, ∀ t, L t → D A t n

theorem sublevels : Dominates A G ↔ ∀ m, ∃ n, Restricted A G m n := by
  constructor
  · exact fun h m => h (fun t => NDaccept G t m) ⟨m,fun _ u => u⟩
  · rintro h L ⟨m,ok⟩
    obtain ⟨n,w⟩ := h m
    exact ⟨n,fun t u => w t (ok t u)⟩

def strip (B : Builder (S × U) Q O R I) : Builder S Q O R I :=
  fun v => ((B v).1.1,(B v).2)

def comparisonOutcome (A : TreeAut S Q O R k d) (G : ND S Z U l h) (i₀ : I)
    (m n : ℕ) (B : Builder (S × U) Q O R I) (δ : ℕ → Bool) :=
  BranchOK G m (inputTree (strip B)) (fun v => (B v).1.2) δ →
    Success A i₀ n (letters (strip B) δ) δ

def Jm (A : TreeAut S Q O R k d) (G : ND S Z U l h) (i₀ : I) (m n : ℕ) :=
  ∃ σ : Inspector (S × U) Q O R I,
    ∀ B δ, follows B σ δ → comparisonOutcome A G i₀ m n B δ

theorem candidate_trace (w : Restricted A G m n) (i₀ : I) (B : Builder (S × U) Q O R I) :
    ∃ δ, comparisonOutcome A G i₀ m n B δ := by
  by_cases ok : ∀ δ, BranchOK G m (inputTree (strip B)) (fun v => (B v).1.2) δ
  · obtain ⟨δ,z⟩ := trace_runner (w _ ⟨_,ok⟩) i₀
    exact ⟨δ,fun _ => z⟩
  · obtain ⟨δ,z⟩ := not_forall.mp ok
    exact ⟨δ,fun u => (z u).elim⟩

theorem comparison_upper {b : ℕ} (comp : Compression A i₀ n b)
    (h : Jm A G i₀ m n) : Restricted A G m b := by
  obtain ⟨σ,win⟩ := h
  rintro t ⟨u,w⟩
  by_contra fail
  obtain ⟨B,rfl,loss⟩ := comp t fail
  let C : Builder (S × U) Q O R I := fun v => (((B v).1,u v),(B v).2)
  obtain ⟨δ,c⟩ := compatible C σ
  exact loss δ (win C δ c (w δ))

theorem comparison_reduce {H : ℕ → ℕ} (comp : ∀ n, Compression A i₀ n (H n))
    (det : ∀ m n, Jm A G i₀ m n ∨ ∃ B, ∀ δ, ¬ comparisonOutcome A G i₀ m n B δ) :
    Dominates A G ↔ ∀ m, ∃ n, Jm A G i₀ m n := by
  rw [sublevels]
  constructor
  · intro h m
    obtain ⟨n,p⟩ := h m
    rcases det m n with ok|⟨B,f⟩
    · exact ⟨n,ok⟩
    obtain ⟨δ,g⟩ := candidate_trace p i₀ B
    exact (f δ g).elim
  · intro h m
    obtain ⟨n,g⟩ := h m
    exact ⟨_,comparison_upper (comp n) g⟩

end Parity
