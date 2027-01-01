module
public import Parity.Rounds
public import Parity.Fairness

@[expose] public section
namespace Parity

variable {X : Type} [Fintype X]

theorem uniform_time (P : X → ℕ → Prop) (event : ∀ x, ∃ n, ∀ i ≥ n, P x i) :
    ∃ n, ∀ i ≥ n, ∀ x, P x i := by
  choose a h using event
  exact ⟨Finset.univ.sup a,fun i hi x => h x i
    ((Finset.le_sup (f := a) (Finset.mem_univ x)).trans hi)⟩

noncomputable def recurrent (w : ℕ → X) : Finset X := by
  classical
  exact Finset.univ.filter (fun x => Often (fun i => w i = x))

theorem recurrent_mem {w : ℕ → X} {x : X} :
    x ∈ recurrent w ↔ Often (fun i => w i = x) := by
  classical
  simp [recurrent]

theorem recurrent_tail (w : ℕ → X) : ∃ n, ∀ i ≥ n, w i ∈ recurrent w := by
  classical
  obtain ⟨n,h⟩ := uniform_time (fun x i => w i = x → x ∈ recurrent w) (by
    intro x
    by_cases e : x ∈ recurrent w
    · exact ⟨0,fun _ _ _ => e⟩
    obtain ⟨a,z⟩ := no_often (mt recurrent_mem.mpr e)
    exact ⟨a,fun i hi eq => (z i hi eq).elim⟩)
  exact ⟨n,fun i hi => h i hi _ rfl⟩

theorem often_recurrent (w : ℕ → X) (P : X → Prop) :
    Often (fun i => P (w i)) ↔ ∃ x ∈ recurrent w, P x := by
  constructor
  · intro h
    obtain ⟨n,t⟩ := recurrent_tail w
    obtain ⟨i,lo,ok⟩ := h n
    exact ⟨_,t i lo,ok⟩
  · rintro ⟨x,m,p⟩ a
    obtain ⟨i,h,e⟩ := recurrent_mem.mp m a
    exact ⟨i,h,by simpa only [e] using p⟩

theorem recurrent_wins (w : ℕ → X) (p : X → ℕ) :
    Wins (fun i => p (w i)) ↔ ∃ x ∈ recurrent w, p x % 2 = 0 ∧
      ∀ y ∈ recurrent w, p y ≤ p x := by
  constructor
  · rintro ⟨v,e,⟨a,h⟩,hit⟩
    obtain ⟨x,m,rfl⟩ := (often_recurrent w (fun x => p x = v)).mp hit
    refine ⟨x,m,e,fun y my => ?_⟩
    obtain ⟨i,l,rfl⟩ := recurrent_mem.mp my a
    exact h i l
  · rintro ⟨x,m,e,mx⟩
    obtain ⟨n,t⟩ := recurrent_tail w
    exact ⟨p x,e,⟨n,fun i hi => mx _ (t i hi)⟩,
      (often_recurrent w (fun y => p y = p x)).mpr ⟨x,m,rfl⟩⟩

-- For each possible closing letter keep the letters read since its last
-- occurrence. The largest set seen infinitely often is the recurrent set.
abbrev Recent (X : Type) := X → Finset X
variable [DecidableEq X]

def remember (m : Recent X) (x : X) : Recent X :=
  fun y => if x = y then ∅ else insert x (m y)

def window (m : Recent X) (x : X) := insert x (m x)

def recColour (test : Finset X → Prop) [DecidablePred test] (s : Finset X) :=
  2 * s.card + if test s then 0 else 1

omit [Fintype X] in
theorem recColour_le (test : Finset X → Prop) [DecidablePred test] {s t : Finset X}
    (sub : s ⊆ t) : recColour test s ≤ recColour test t := by
  by_cases eq : s = t
  · rw [eq]
  have lt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩)
  unfold recColour
  split_ifs <;> omega

variable {w : ℕ → X} {m : ℕ → Recent X}

theorem window_tail (step : ∀ i, m (i+1) = remember (m i) (w i)) :
    ∃ n, ∀ i ≥ n, window (m i) (w i) ⊆ recurrent w := by
  obtain ⟨a,t⟩ := recurrent_tail w
  obtain ⟨n,h⟩ := uniform_time (fun x i => x ∈ recurrent w → m i x ⊆ recurrent w) (by
    intro x
    by_cases r : x ∈ recurrent w
    · obtain ⟨j,l,e⟩ := recurrent_mem.mp r a
      refine ⟨j+1,?_⟩
      intro i hi _
      induction i,hi using Nat.le_induction with
      | base => simp [step,remember,e]
      | succ i hi ih =>
        rw [step,remember]
        split
        · exact Finset.empty_subset _
        · exact Finset.insert_subset (t i (by omega)) ih
    · exact ⟨0,fun _ _ g => (r g).elim⟩)
  exact ⟨max a n,fun i hi => Finset.insert_subset (t i (by omega))
    (h i (by omega) _ (t i (by omega)))⟩

theorem window_often (step : ∀ i, m (i+1) = remember (m i) (w i)) :
    Often (fun i => window (m i) (w i) = recurrent w) := by
  classical
  intro b
  obtain ⟨n,h⟩ := window_tail step
  let a := max b n
  let done := fun i => ∀ x ∈ recurrent w, ∃ j, a ≤ j ∧ j ≤ i ∧ w j = x
  have ex : ∃ i, done i := by
    obtain ⟨i,u⟩ := uniform_time (fun x i => x ∈ recurrent w →
        ∃ j, a ≤ j ∧ j ≤ i ∧ w j = x) (by
      intro x
      by_cases r : x ∈ recurrent w
      · obtain ⟨j,l,e⟩ := recurrent_mem.mp r a
        exact ⟨j,fun _ ge _ => ⟨j,l,ge,e⟩⟩
      · exact ⟨0,fun _ _ g => (r g).elim⟩)
    exact ⟨i,u i le_rfl⟩
  let i := Nat.find ex
  have d : done i := Nat.find_spec ex
  obtain ⟨t,u⟩ := recurrent_tail w
  obtain ⟨_,l,g,_⟩ := d _ (u t le_rfl)
  have lo : a ≤ i := l.trans g
  have fresh : ∀ j, a ≤ j → j < i → w j ≠ w i := by
    intro j lj lt eq
    apply Nat.find_min ex (show i-1 < i by omega)
    intro y r
    obtain ⟨k,hk,ub,z⟩ := d y r
    by_cases e : k = i
    · subst k
      exact ⟨j,lj,by omega,eq.trans z⟩
    exact ⟨k,hk,by omega,z⟩
  refine ⟨i,(le_max_left _ _).trans lo,Finset.Subset.antisymm
    (h i ((le_max_right _ _).trans lo)) ?_⟩
  intro x hx
  obtain ⟨j,lj,le,rfl⟩ := d x hx
  rcases le.eq_or_lt with eq|lt
  · subst j
    exact Finset.mem_insert_self _ _
  have keep : ∀ k, j < k → k ≤ i → w j ∈ m k (w i) := by
    intro k h' hi
    induction k,h' using Nat.le_induction with
    | base => simp [step,remember,fresh j lj lt]
    | succ k hk ih =>
      rw [step,remember,ite_eq_right (fresh k (by omega) hi)]
      exact Finset.mem_insert_of_mem (ih (by omega))
  exact Finset.mem_insert_of_mem (keep i lt le_rfl)

theorem monitor_correct (test : Finset X → Prop) [DecidablePred test]
    (step : ∀ i, m (i+1) = remember (m i) (w i)) :
    Wins (fun i => recColour test (window (m i) (w i))) ↔ test (recurrent w) := by
  obtain ⟨a,h⟩ := window_tail step
  have peak : Peak (fun i => recColour test (window (m i) (w i))) (recColour test (recurrent w)) := by
    refine ⟨⟨a,fun i l => recColour_le test (h i l)⟩,fun b => ?_⟩
    obtain ⟨i,l,e⟩ := window_often step b
    exact ⟨i,l,congrArg (recColour test) e⟩
  constructor
  · rintro ⟨j,e,p⟩
    have eq := peak_unique p peak
    by_contra ne
    simp [recColour,ne] at eq
    omega
  · intro ok
    exact ⟨_,by simp [recColour,ok],peak⟩

end Parity
