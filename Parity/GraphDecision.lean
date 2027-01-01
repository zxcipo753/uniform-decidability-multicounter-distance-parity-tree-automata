module
public import Parity.Envelope

@[expose] public section
namespace Parity

variable {M S Q O R : Type} {k d b : ℕ}

def vertexBlock (A : TreeAut S Q O R k d) (G : Generator S M) (b : ℕ) :
    Rule (M × Control Q k b) :=
  fun x T => ∀ o, ∃ r,
    let e := A.next (G.readout x.1) x.2.1 o r
    (∀ i, costAfter x.2.2 e i ≤ b) → T e.2.2.1.val (G.advance x.1 e.1,childState x.2.2 e)

theorem graph_denial (A : TreeAut S Q O R k d) (G : Generator S M)
    (fail : ¬ D A (unfoldTree G) b) :
    ∃ U, U (G.init,initial A b) ∧ Region (vertexBlock A G b) (d+1) False U := by
  obtain ⟨U,r,T,h,c,w⟩ := positional (vertexBlock A G b) (d+1) False
  refine ⟨U,?_,r⟩
  by_contra hn
  let f := fun x : AtNode Q k b => (memory G x.1,x.2)
  apply fail
  apply runner_region (D' := fun x => ¬ U (f x)) _ hn
  refine ⟨fun x p y => T (f x) p (f y),?_,fun x p y u lt e => c _ _ _ u lt e,
    fun x p path => w (f ∘ x) p path⟩
  exact fun x u => h (f x) u

abbrev Certificate (M Q : Type) [Fintype Q] [Fintype M] (k b d : ℕ) :=
  (M × Control Q k b → Bool) × (M × Control Q k b → Fin (d+1) →
    Fin (Fintype.card (M × Control Q k b)+1))

variable [Fintype M] [Fintype Q]

def Denied (A : TreeAut S Q O R k d) (G : Generator S M) (b : ℕ)
    (C : Certificate M Q k b d) :=
  C.1 (G.init,initial A b) = true ∧
    ∀ x, C.1 x = true → vertexBlock A G b x
      (fun p y => C.1 y = true ∧ Progress p (C.2 x) (C.2 y))

instance decideDenied [Fintype O] [Fintype R] (A : TreeAut S Q O R k d)
    (G : Generator S M) (b : ℕ) : DecidablePred (Denied A G b) := by
  intro C
  unfold Denied vertexBlock Progress
  dsimp only
  infer_instance

theorem denial_iff [Nonempty R] (A : TreeAut S Q O R k d) (G : Generator S M) (b : ℕ) :
    (∃ C, Denied A G b C) ↔ ¬ D A (unfoldTree G) b := by
  classical
  constructor
  · rintro ⟨C,root,h⟩
    let f := fun x : AtNode Q k b => (memory G x.1,x.2)
    let U := fun x => C.1 (f x) = true
    apply refuting_region (U := U) root
    refine ⟨fun x p y => U y ∧ Progress p (C.2 (f x)) (C.2 (f y)),
      fun x u => h _ u,fun _ _ _ _ _ e => e.1,?_⟩
    intro x p path
    exact iff_false_intro (progress_loses (fun i => C.2 (f (x i))) (fun i => (path i).2.1)
      (fun i => (path i).2.2.2))
  intro fail
  obtain ⟨U,root,T,h,c,w⟩ := graph_denial A G fail
  obtain ⟨r,hr⟩ := progress_ranks w
  let f := fun j x => r x j
  let C : Certificate M Q k b d := (fun x => decide (U x),
    fun x j => ⟨orderCode (f j) x,Nat.lt_succ_of_le (Finset.card_le_univ _)⟩)
  refine ⟨C,decide_eq_true root,fun x hx o => ?_⟩
  have u : U x := of_decide_eq_true hx
  obtain ⟨a,ha⟩ := h x u o
  refine ⟨a,fun safe => ?_⟩
  have z := ha safe
  refine ⟨decide_eq_true (c _ _ _ u (A.next _ _ _ _).2.2.1.isLt z),fun j even le => ?_⟩
  have p := hr _ _ _ u z j even le
  exact ⟨orderCode_le (f := f j) p.1,fun eq => orderCode_lt (f := f j) (p.2 eq)⟩

variable [DecidableEq M] [DecidableEq Q] [Fintype O] [Fintype R] [Nonempty R]

def levelTest (A : TreeAut S Q O R k d) (G : Generator S M) (b : ℕ) : Bool :=
  !decide (∃ C, Denied A G b C)

theorem level_test_correct (A : TreeAut S Q O R k d) (G : Generator S M) (b : ℕ) :
    levelTest A G b = true ↔ D A (unfoldTree G) b := by
  by_cases h : ∃ C, Denied A G b C
  · rw [levelTest,decide_eq_true h]
    simp [(denial_iff A G b).mp h]
  · rw [levelTest,decide_eq_false h]
    have w : D A (unfoldTree G) b := by_contra fun fail => h ((denial_iff A G b).mpr fail)
    simp [w]

theorem level_test_false (A : TreeAut S Q O R k d) (G : Generator S M) (b : ℕ) :
    levelTest A G b = false ↔ ¬ D A (unfoldTree G) b := by
  rw [← level_test_correct]
  simp

abbrev GraphData (S : Type) (m : ℕ) := Fin m × (Fin m → S) × (Fin m → Bool → Fin m)

def generator {m : ℕ} (g : GraphData S m) : Generator S (Fin m) := ⟨g.1,g.2.1,g.2.2⟩

variable [Fintype S] [Encodable S]
abbrev GraphQuery (S : Type) := (m : ℕ) → Generator S (Fin m) → Bool

def queryHit (p : GraphQuery S) (m : ℕ) := ∃ g : GraphData S m, p m (generator g) = true

instance queryDecide (p : GraphQuery S) : DecidablePred (queryHit p) := by
  intro m
  unfold queryHit
  infer_instance

def locateGraph (p : GraphQuery S) (h : ∃ m, queryHit p m) :
    Σ m, Generator S (Fin m) :=
  let m := Nat.find h
  let g : {g : GraphData S m // p m (generator g) = true} :=
    selectFinite (Nat.find_spec h : ∃ g : GraphData S m, p m (generator g) = true)
  ⟨m,generator g.val⟩

theorem locate_graph_correct (p : GraphQuery S) (h : ∃ m, queryHit p m) :
    p (locateGraph p h).1 (locateGraph p h).2 = true :=
  (selectFinite (Nat.find_spec h : ∃ g : GraphData S (Nat.find h),
    p (Nat.find h) (generator g) = true)).property

variable {Z U V : Type} {l e : ℕ} [Fintype Z] [DecidableEq Z] [Fintype U] [Fintype V] [Nonempty V]

def separateQuery (A : TreeAut S Q O R k d) (B : TreeAut S Z U V l e) (n m : ℕ) :
    GraphQuery S := fun _ G => levelTest B G m && !levelTest A G n

omit [Fintype S] [Encodable S] in
theorem separation_search (A : TreeAut S Q O R k d) (B : TreeAut S Z U V l e)
    {m n : ℕ} (fail : ¬ ∀ t, D B t m → D A t n) :
    ∃ i, queryHit (separateQuery A B n m) i := by
  push Not at fail
  obtain ⟨t,h,z⟩ := fail
  obtain ⟨_,⟨i,G,rfl⟩,a,c⟩ := finite_model (fold_and (fold_level h) (fold_failure z))
  refine ⟨i,(G.init,G.readout,G.advance),?_⟩
  change (levelTest B G m && !levelTest A G n) = true
  simp [level_test_correct,level_test_false,a,c]

def separateGraph (A : TreeAut S Q O R k d) (B : TreeAut S Z U V l e)
    {m n : ℕ} (fail : ¬ ∀ t, D B t m → D A t n) :=
  locateGraph (separateQuery A B n m) (separation_search A B fail)

theorem separate_graph_correct (A : TreeAut S Q O R k d) (B : TreeAut S Z U V l e)
    {m n : ℕ} (fail : ¬ ∀ t, D B t m → D A t n) :
    D B (unfoldTree (separateGraph A B fail).2) m ∧
    ¬ D A (unfoldTree (separateGraph A B fail).2) n := by
  have h := locate_graph_correct (separateQuery A B n m) (separation_search A B fail)
  simpa [separateGraph,separateQuery,level_test_correct,level_test_false] using h

end Parity
