module
public import Parity.GraphDecision

@[expose] public section
namespace Parity

variable {S Q O R Z U V : Type} {k d e : ℕ}

def domain (B : TreeAut S Z U V 0 e) := {t | D B t 0}

theorem domain_regular [Finite Z] [Finite U] [Finite V] [Nonempty U] [Nonempty V]
    (B : TreeAut S Z U V 0 e) : RegularLanguage (domain B) :=
  ⟨Z,U,V,e,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,B,fun _ => Iff.rfl⟩

variable [Fintype Q] [DecidableEq Q] [Fintype O] [Fintype R] [Nonempty O] [Nonempty R]
  [Fintype Z] [DecidableEq Z] [Fintype U] [Fintype V] [Nonempty U] [Nonempty V]

-- For a fixed presentation the monitor size bounds every finite value.
-- This avoids a second unbounded search over caps for a single tree.
def gapQuery (A : TreeAut S Q O R k d) (B : TreeAut S Z U V 0 e) (b : ℕ) : GraphQuery S :=
  fun m G => levelTest B G 0 && levelTest A G (Fintype.card (WatchVertex (Fin m) Q k d)) &&
    !levelTest A G b

omit [Nonempty O] [Nonempty U] in
theorem gap_query_iff (A : TreeAut S Q O R k d) (B : TreeAut S Z U V 0 e)
    (b m : ℕ) (G : Generator S (Fin m)) :
    gapQuery A B b m G = true ↔
      (unfoldTree G ∈ domain B ∧ FiniteCost A (unfoldTree G)) ∧ ¬ D A (unfoldTree G) b := by
  have small : D A (unfoldTree G) (Fintype.card (WatchVertex (Fin m) Q k d)) ↔
      FiniteCost A (unfoldTree G) :=
    ⟨fun h => ⟨_,h⟩,fun h => regular_env_cap A G (finite_env h)⟩
  rw [← small]
  simp [gapQuery,level_test_correct,level_test_false,domain]

theorem gap_search_iff (A : TreeAut S Q O R k d) (B : TreeAut S Z U V 0 e) (b : ℕ) :
    (∃ i, queryHit (gapQuery A B b) i) ↔ ¬ Steady A (domain B) b := by
  constructor
  · rintro ⟨i,g,yes⟩ ok
    obtain ⟨⟨a,c⟩,n⟩ := (gap_query_iff A B b i (generator g)).mp yes
    exact n ((cutoff_iff A (domain_regular B) b).mp ok ⟨a,finite_env c⟩)
  intro bad
  obtain ⟨_,⟨i,G,rfl⟩,a,m,gt,c,no⟩ := stabilization_witness A (domain_regular B) bad
  exact ⟨i,(G.init,G.readout,G.advance),(gap_query_iff A B b i G).mpr
    ⟨⟨a,m,c⟩,no b gt⟩⟩

variable [Fintype S] [Encodable S]

def aboveCutoff (A : TreeAut S Q O R k d) (B : TreeAut S Z U V 0 e) (b : ℕ)
    (bad : ¬ Steady A (domain B) b) :=
  locateGraph (gapQuery A B b) ((gap_search_iff A B b).mpr bad)

theorem above_cutoff_correct (A : TreeAut S Q O R k d) (B : TreeAut S Z U V 0 e) (b : ℕ)
    (bad : ¬ Steady A (domain B) b) :
    let t := unfoldTree (aboveCutoff A B b bad).2
    t ∈ domain B ∧ FiniteCost A t ∧ ¬ D A t b := by
  let G := aboveCutoff A B b bad
  obtain ⟨⟨a,h⟩,c⟩ := (gap_query_iff A B b G.1 G.2).mp
    (locate_graph_correct (gapQuery A B b) ((gap_search_iff A B b).mpr bad))
  exact ⟨a,h,c⟩

omit [Nonempty O] [Fintype S] [Encodable S] in
theorem has_level {m : ℕ} (A : TreeAut S Q O R k d) (G : Generator S (Fin m))
    (h : FiniteCost A (unfoldTree G)) : ∃ n, levelTest A G n = true := by
  obtain ⟨n,ok⟩ := h
  exact ⟨n,(level_test_correct A G n).mpr ok⟩

def graphValue {m : ℕ} (A : TreeAut S Q O R k d) (G : Generator S (Fin m))
    (h : FiniteCost A (unfoldTree G)) := Nat.find (has_level A G h)

omit [Nonempty O] [Fintype S] [Encodable S] in
theorem graph_value_exact {m : ℕ} (A : TreeAut S Q O R k d) (G : Generator S (Fin m))
    (h : FiniteCost A (unfoldTree G)) (b : ℕ) :
    graphValue A G h ≤ b ↔ D A (unfoldTree G) b := by
  exact ⟨level_mono ((level_test_correct A G _).mp (Nat.find_spec (has_level A G h))),
    fun ok => Nat.find_min' (has_level A G h) ((level_test_correct A G b).mpr ok)⟩

end Parity
