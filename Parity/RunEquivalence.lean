module
public import Parity.Comparison
public import Parity.Regular

@[expose] public section
namespace Parity

variable {S Q O R Z U I : Type} {k d m n W : ℕ} {A : TreeAut S Q O R k d}

def alternate (G : ND S Q O k d) : TreeAut S Q O Bool k d :=
  ⟨G.init,fun a q o r => (r,G.transition a q o r)⟩

theorem candidate_location (G : ND S Q O k d) (t : Tree S) (s : Tree O) (l : List Bool) :
    location (alternate G) t s l = (l,(candidate G t s l).1) ∧
    total (alternate G) t s l = (candidate G t s l).2 := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons a l ih =>
    rw [location,total,edge,ih.1,ih.2,candidate]
    exact ⟨rfl,rfl⟩

theorem every_node (l : List Bool) : ∃ δ j, past δ j = l := by
  induction l using List.reverseRec with
  | nil => exact ⟨fun _ => false,0,rfl⟩
  | append_singleton l a ih =>
    obtain ⟨δ,j,rfl⟩ := ih
    let δ' : ℕ → Bool := fun k => Nat.casesOn k a δ
    refine ⟨δ',j+1,?_⟩
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [past,ih,past]
      rfl

theorem nd_run (G : ND S Q O k d) (t : Tree S) (m : ℕ) :
    D (alternate G) t m ↔ NDaccept G t m := by
  have eq : ∀ u : Tree O, ∀ δ : ℕ → Bool,
      (fun j => (edge (alternate G) t u (past δ j) (δ j)).2.2.1.val) =
      (fun j => let v := past δ j
                (G.transition (t v) (candidate G t u v).1 (u v) (δ j)).2.1.val) := by
    intro u δ
    funext j
    rw [edge,(candidate_location G t u _).1]
    rfl
  constructor
  · rintro ⟨s,w,b⟩
    refine ⟨s,fun δ => ⟨fun j => ?_,(eq s δ) ▸ w δ⟩⟩
    rw [← (candidate_location G t s _).2]
    exact b _
  · rintro ⟨u,h⟩
    refine ⟨u,fun δ => ?_,fun l => ?_⟩
    · rw [eq]
      exact (h δ).2
    · obtain ⟨δ,j,rfl⟩ := every_node l
      rw [(candidate_location G t u _).2]
      exact (h δ).1 j

theorem nd_uniform (G : ND S Q O k d) :
    (∃ n, Universal (alternate G) n) ↔ ∃ n, ∀ t, NDaccept G t n :=
  exists_congr fun n => forall_congr' fun t => nd_run G t n

theorem fixed_upper [Nonempty R] (win : J A (pack (k := k) n 0) n) : Universal A n :=
  (announcement (Or.inl win) (capped_compression A n)).2 win

theorem zero_upper [Nonempty R] {F : TreeAut S Q O R 0 d} {i : I} (win : J F i n) :
    Universal F n :=
  (announcement (Or.inl win) (zero_compression F i n)).2 win

theorem capped_comparison_upper [Nonempty R] {l h : ℕ} {G : ND S Z U l h}
    (win : Jm A G (pack (k := k) n 0) m n) : Restricted A G m n :=
  comparison_upper (capped_compression A n) win

theorem bounds_reduction [Nonempty R] {i : I}
    (det : ∀ n, J A i n ∨ ∃ B, Refutes A i n B)
    (extract : 0 < k → ∀ n t, ¬ P A t (responseCap k W d n) →
      ∃ F, ChainDefense A t F i n) :
    (∀ n, J A i n → Universal A (H k W d n)) ∧
    ((∃ b, Universal A b) ↔ ∃ n, J A i n) := by
  apply uniform_bounds det _ extract
  intro eq n
  subst k
  exact zero_compression A i n

end Parity
