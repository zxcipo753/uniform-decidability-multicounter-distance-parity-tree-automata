module
public import Parity.JointFolding

@[expose] public section
namespace Parity

variable {S Q O R Z U V : Type} {k d b l e : ℕ}

-- Languages recognized by total finite alternating parity automata.
def RegularLanguage (C : Set (Tree S)) :=
  ∃ (Z U V : Type) (e : ℕ), Finite Z ∧ Finite U ∧ Finite V ∧ Nonempty U ∧ Nonempty V ∧
    ∃ B : TreeAut S Z U V 0 e, ∀ t, t ∈ C ↔ D B t 0

theorem regular_agreement [Fintype Q] [Nonempty R] (A : TreeAut S Q O R k d)
    (t : Tree S) (regular : RegularTree t) : FiniteCost A t ↔ Env A t := by
  obtain ⟨m,G,rfl⟩ := regular
  exact ⟨finite_env,fun h => ⟨_,regular_env_cap A G h⟩⟩

theorem fold_language {C : Set (Tree S)} (reg : RegularLanguage C) {t : Tree S}
    (mem : t ∈ C) : Foldable t (fun v => v ∈ C) := by
  obtain ⟨Z,U,V,e,fz,_,_,_,nv,B,g⟩ := reg
  let _ := Fintype.ofFinite Z
  obtain ⟨I,fi,s,p⟩ := fold_level ((g t).mp mem)
  exact ⟨I,fi,s,fun f a h => (g _).mpr (p f a h)⟩

theorem fold_outside {C : Set (Tree S)} (reg : RegularLanguage C) {t : Tree S}
    (miss : t ∉ C) : Foldable t (fun v => v ∉ C) := by
  obtain ⟨Z,U,V,e,fz,_,_,_,nv,B,g⟩ := reg
  let _ := Fintype.ofFinite Z
  obtain ⟨I,fi,s,p⟩ := fold_failure (mt (g t).mpr miss)
  exact ⟨I,fi,s,fun f a h => mt (g _).mp (p f a h)⟩

theorem regular_difference {C E : Set (Tree S)} (c : RegularLanguage C) (e : RegularLanguage E)
    {t : Tree S} (yes : t ∈ C) (no : t ∉ E) :
    ∃ v, RegularTree v ∧ v ∈ C ∧ v ∉ E :=
  finite_model (fold_and (fold_language c yes) (fold_outside e no))

variable [Fintype Q] [Finite O] [Finite R] [Nonempty O] [Nonempty R]

theorem regular_env (A : TreeAut S Q O R k d) : RegularLanguage {t | Env A t} :=
  ⟨WatchState Q k d,O,R,watchMax k d,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,envAutomaton A,fun t => (watch_iff A t).symm⟩

theorem envelope (A : TreeAut S Q O R k d) :
    IsLeast {C : Set (Tree S) | RegularLanguage C ∧ {t | FiniteCost A t} ⊆ C}
      {t | Env A t} ∧
    ∀ t, RegularTree t → (FiniteCost A t ↔ Env A t) := by
  refine ⟨⟨⟨regular_env A,fun _ => finite_env⟩,?_⟩,regular_agreement A⟩
  intro C h t yes
  by_contra no
  obtain ⟨v,r,y,n⟩ := regular_difference (regular_env A) h.1 yes no
  exact n (h.2 ((regular_agreement A v r).mpr y))

def Steady (A : TreeAut S Q O R k d) (C : Set (Tree S)) (b : ℕ) :=
  ∀ m ≥ b, C ∩ {t | D A t m} = C ∩ {t | D A t b}

omit [Fintype Q] [Finite O] [Finite R] [Nonempty O] [Nonempty R] in
theorem level_mono {A : TreeAut S Q O R k d} {t : Tree S} {m : ℕ}
    (h : D A t b) (le : b ≤ m) : D A t m := by
  obtain ⟨s,w,p⟩ := h
  exact ⟨s,w,fun l i => (p l i).trans le⟩

theorem cutoff_gap (A : TreeAut S Q O R k d) {C : Set (Tree S)} (reg : RegularLanguage C)
    {t : Tree S} (c : t ∈ C) (y : Env A t) (n : ¬ D A t b) :
    ∃ v, RegularTree v ∧ v ∈ C ∧ FiniteCost A v ∧ ¬ D A v b := by
  obtain ⟨v,r,cv,h,no⟩ := finite_model (fold_and (fold_language reg c)
    (fold_and (fold_language (regular_env A) y) (fold_failure n)))
  exact ⟨v,r,cv,(regular_agreement A v r).mpr h,no⟩

theorem cutoff_iff (A : TreeAut S Q O R k d) {C : Set (Tree S)}
    (reg : RegularLanguage C) (b : ℕ) :
    Steady A C b ↔ C ∩ {t | Env A t} ⊆ {t | D A t b} := by
  constructor
  · rintro stable t ⟨c,y⟩
    by_contra miss
    obtain ⟨v,_,cv,⟨m,dm⟩,no⟩ := cutoff_gap A reg c y miss
    have good : v ∈ C ∩ {t | D A t (max m b)} := ⟨cv,level_mono dm (le_max_left m b)⟩
    rw [stable _ (le_max_right m b)] at good
    exact no good.2
  intro inc m le
  exact Set.Subset.antisymm (fun _ h => ⟨h.1,inc ⟨h.1,finite_env ⟨m,h.2⟩⟩⟩)
    (fun _ h => ⟨h.1,level_mono h.2 le⟩)

theorem stabilization_witness (A : TreeAut S Q O R k d) {C : Set (Tree S)}
    (reg : RegularLanguage C) (bad : ¬ Steady A C b) :
    ∃ v, RegularTree v ∧ v ∈ C ∧ ∃ m > b, D A v m ∧ ∀ i < m, ¬ D A v i := by
  classical
  have fail := mt (cutoff_iff A reg b).mpr bad
  obtain ⟨t,⟨c,y⟩,n⟩ := Set.not_subset.mp fail
  obtain ⟨v,r,cv,h,no⟩ := cutoff_gap A reg c y n
  unfold FiniteCost at h
  have low : b < Nat.find h := lt_of_not_ge fun le => no (level_mono (Nat.find_spec h) le)
  exact ⟨v,r,cv,_,low,Nat.find_spec h,fun i hi => Nat.find_min h hi⟩

theorem limit_language (A : TreeAut S Q O R k d) {C : Set (Tree S)}
    (reg : RegularLanguage C) (ok : Steady A C b) :
    C ∩ {t | D A t b} = C ∩ {t | Env A t} :=
  Set.Subset.antisymm (fun _ h => ⟨h.1,finite_env ⟨_,h.2⟩⟩)
    (fun _ h => ⟨h.1,(cutoff_iff A reg b).mp ok h⟩)

-- Both arguments may alternate. No pathwise choice of an input tree.
def PreorderOnTrees (A : TreeAut S Q O R k d) (B : TreeAut S Z U V l e) :=
  ∀ L : Set (Tree S), (∃ m, ∀ t ∈ L, D B t m) → ∃ n, ∀ t ∈ L, D A t n

omit [Fintype Q] [Finite O] [Finite R] [Nonempty O] [Nonempty R] in
theorem alternating_sublevels (A : TreeAut S Q O R k d) (B : TreeAut S Z U V l e) :
    PreorderOnTrees A B ↔ ∀ m, ∃ n, ∀ t, D B t m → D A t n := by
  constructor
  · exact fun h m => h {t | D B t m} ⟨m,fun _ ht => ht⟩
  rintro h L ⟨m,ok⟩
  obtain ⟨n,g⟩ := h m
  exact ⟨n,fun t mem => g t (ok t mem)⟩

omit [Finite O] [Finite R] [Nonempty O] in
theorem alternating_obstruction [Fintype Z] [Nonempty V]
    (A : TreeAut S Q O R k d) (B : TreeAut S Z U V l e) :
    ¬ PreorderOnTrees A B ↔
    ∃ m, ∀ n, ∃ t, RegularTree t ∧ D B t m ∧ ¬ D A t n := by
  rw [alternating_sublevels]
  push Not
  constructor
  · rintro ⟨m,h⟩
    refine ⟨m,fun n => ?_⟩
    obtain ⟨t,y,no⟩ := h n
    exact finite_model (fold_and (fold_level y) (fold_failure no))
  rintro ⟨m,h⟩
  refine ⟨m,fun n => ?_⟩
  obtain ⟨t,_,y,no⟩ := h n
  exact ⟨t,y,no⟩

end Parity
