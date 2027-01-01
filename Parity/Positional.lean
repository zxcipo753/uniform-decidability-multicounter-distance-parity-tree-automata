module
public import Parity.Height

@[expose] public section
namespace Parity

-- A rule accepts a set of round outcomes at a vertex. Its dual rejects
-- the complement. Only priorities below n are continuing outcomes.
abbrev Rule (X : Type) := X → (ℕ → X → Prop) → Prop
abbrev Policy (X : Type) := X → ℕ → X → Prop

variable {X : Type} {n : ℕ} {g : Rule X} {b : Prop} {D : X → Prop}

def dual (g : Rule X) : Rule X := fun x f => ¬ g x (fun p y => ¬ f p y)

def Region (g : Rule X) (n : ℕ) (b : Prop) (D : X → Prop) :=
  ∃ T : Policy X, (∀ x, D x → g x (T x)) ∧
    (∀ x p y, D x → p < n → T x p y → D y) ∧
    ∀ (x : ℕ → X) (p : ℕ → ℕ),
      (∀ j, D (x j) ∧ p j < n ∧ T (x j) (p j) (x (j+1))) → (Wins p ↔ b)

def Settled (g : Rule X) (n : ℕ) (b : Prop) :=
  ∃ D, Region g n b D ∧ Region (dual g) n (¬ b) (fun x => ¬ D x)

theorem dual_dual (g : Rule X) : dual (dual g) = g := by
  classical
  funext x f
  simp [dual]

theorem settled_flip (h : Settled (dual g) n (¬ b)) : Settled g n b := by
  obtain ⟨D,r,s⟩ := h
  rw [dual_dual,not_not] at s
  exact ⟨fun x => ¬ D x,s,by simpa only [not_not] using r⟩

theorem constant_tail {Y : Type*} [LinearOrder Y] [WellFoundedLT Y] (f : ℕ → Y)
    (h : ∀ j, f (j+1) ≤ f j) : ∃ a, ∀ j, f (a+j) = f a := by
  obtain ⟨_,⟨a,rfl⟩,lo⟩ := wellFounded_lt.has_min (Set.range f) ⟨_,0,rfl⟩
  refine ⟨a,fun j => le_antisymm ?_ (le_of_not_gt (lo _ ⟨a+j,rfl⟩))⟩
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact (h (a+j)).trans ih

-- At each position use the earliest region containing it. A play can
-- change to an earlier policy only finitely often.
theorem largest_region (g : Rule X) (n : ℕ) (b : Prop) :
    ∃ D, Region g n b D ∧ ∀ S, Region g n b S → ∀ x, S x → D x := by
  classical
  let D := fun x => ∃ S, Region g n b S ∧ S x
  have pick : ∀ x, ∃ S, Region g n b S ∧ (D x → S x) := by
    intro x
    by_cases dx : D x
    · obtain ⟨S,r,h⟩ := dx
      exact ⟨S,r,fun _ => h⟩
    · exact ⟨fun _ => False,⟨fun _ _ _ => False,fun _ h => h.elim,
        fun _ _ _ h => h.elim,fun _ _ h => (h 0).1.elim⟩,dx⟩
  choose S good mem using pick
  choose T localRule close path using fun i => good i
  obtain ⟨ord,wf⟩ := exists_wellFoundedLT X
  let := ord
  let := wf
  have first : ∀ x, ∃ a, D x → S a x ∧ ∀ i, S i x → a ≤ i := by
    intro x
    by_cases dx : D x
    · obtain ⟨a,h,lo⟩ := wellFounded_lt.has_min {i | S i x} ⟨x,mem x dx⟩
      exact ⟨a,fun _ => ⟨h,fun i u => le_of_not_gt (lo i u)⟩⟩
    · exact ⟨x,fun h => (dx h).elim⟩
  choose a ha using first
  refine ⟨D,⟨fun x => T (a x) x,fun x dx => localRule _ x (ha x dx).1,
    fun x p y dx lt e => ⟨_,good _,close _ x p y (ha x dx).1 lt e⟩,?_⟩,
    fun U w x h => ⟨U,w,h⟩⟩
  intro x p h
  obtain ⟨l,hl⟩ := constant_tail (fun j => a (x j)) (fun j =>
    (ha _ (h (j+1)).1).2 _ (close _ _ _ _ (ha _ (h j).1).1 (h j).2.1 (h j).2.2))
  refine (wins_tail (q := fun j => p (l+j)) l
    (fun i hi => by rw [Nat.add_sub_of_le hi])).trans (path (a (x l))
      (fun j => x (l+j)) _ ?_)
  intro j
  rw [← hl j]
  exact ⟨(ha _ (h (l+j)).1).1,(h (l+j)).2⟩

def cutRule (g : Rule X) (n : ℕ) (D : X → Prop) : Rule X :=
  fun x f => D x ∨ g x (fun p y => D y ∨ p ≠ n ∧ f p y)

theorem attach_region {S : X → Prop} (old : Region g (n+1) b D)
    (more : Region (cutRule g n D) n b S) : Region g (n+1) b (fun x => D x ∨ S x) := by
  classical
  obtain ⟨T,h,c,w⟩ := old
  obtain ⟨U,f,k,z⟩ := more
  let V : Policy X := fun x => if D x then T x else fun p y => D y ∨ p ≠ n ∧ U x p y
  refine ⟨V,?_,?_,?_⟩
  · intro x dx
    unfold V
    split
    · exact h x ‹D x›
    · rename_i a; exact (f x (dx.resolve_left a)).resolve_left a
  · intro x p y dx lt e
    unfold V at e
    split at e
    · exact Or.inl (c _ _ _ ‹D x› lt e)
    · rename_i a
      exact e.imp_right (fun ⟨ne,t⟩ => k _ _ _ (dx.resolve_left a) (by omega) t)
  · intro x p r
    by_cases hit : ∃ i, D (x i)
    · obtain ⟨i,hi⟩ := hit
      have stays : ∀ j, D (x (i+j)) := by
        intro j
        induction j with
        | zero => exact hi
        | succ j ih =>
          exact c _ _ _ ih (r (i+j)).2.1 (by simpa only [V,ite_eq_left ih] using! (r (i+j)).2.2)
      refine (wins_tail (q := fun j => p (i+j)) i
        (fun a l => by rw [Nat.add_sub_of_le l])).trans (w (fun j => x (i+j)) _ ?_)
      exact fun j => ⟨stays j,(r (i+j)).2.1,by
        simpa only [V,ite_eq_left (stays j)] using! (r (i+j)).2.2⟩
    · push Not at hit
      apply z x p
      intro j
      obtain ⟨d,lt,e⟩ := r j
      simp only [V,ite_eq_right (hit j),hit (j+1),false_or] at e
      exact ⟨d.resolve_left (hit j),lt_of_le_of_ne (Nat.le_of_lt_succ lt) e.1,e.2⟩

theorem highest_step (bad : ¬ (n % 2 = 0 ↔ b))
    (ih : ∀ f : Rule X, Settled f n b) : Settled g (n+1) b := by
  classical
  obtain ⟨U,r,maximal⟩ := largest_region g (n+1) b
  obtain ⟨S,a,T,h,c,w⟩ := ih (cutRule g n U)
  have sub : ∀ x, S x → U x := fun x s => maximal _ (attach_region r a) x (Or.inr s)
  let V : Policy X := fun x p y => ¬ U y ∧ (p = n ∨ T x p y)
  refine ⟨U,r,V,?_,fun _ _ _ _ _ e => e.1,?_⟩
  · intro x dx l
    apply h x (fun s => dx (sub x s))
    right
    have eq : (fun p y => ¬ V x p y) =
        (fun p y => U y ∨ p ≠ n ∧ ¬ T x p y) := by
      funext p y
      simp only [V, not_and_or, not_or, not_not]
    rw [eq] at l
    exact l
  · intro x p path
    by_cases often : Often (fun j => p j = n)
    · have peak : Peak p n := ⟨⟨0,fun j _ => Nat.le_of_lt_succ (path j).2.1⟩,often⟩
      have win : Wins p ↔ n % 2 = 0 :=
        ⟨fun ⟨m,e,r'⟩ => (peak_unique r' peak) ▸ e,fun e => ⟨n,e,peak⟩⟩
      exact win.trans (by tauto)
    · obtain ⟨i,last⟩ := no_often often
      refine (wins_tail (q := fun j => p (i+j)) i
        (fun j hj => by rw [Nat.add_sub_of_le hj])).trans (w (fun j => x (i+j)) _ ?_)
      intro j
      obtain ⟨dx,lt,_,e⟩ := path (i+j)
      have ne := last (i+j) (by omega)
      exact ⟨fun s => dx (sub _ s),by omega,e.resolve_left ne⟩

theorem positional (g : Rule X) (n : ℕ) (b : Prop) : Settled g n b := by
  classical
  induction n generalizing b g with
  | zero =>
    let f : ℕ → X → Prop := fun _ _ => False
    exact ⟨fun x => g x f,⟨fun _ => f,fun _ h => h,fun _ _ _ _ l => (Nat.not_lt_zero _ l).elim,
        fun _ _ h => (Nat.not_lt_zero _ (h 0).2.1).elim⟩,
      fun _ _ _ => True,fun x h => by simpa [dual,f] using h,
      fun _ _ _ _ l => (Nat.not_lt_zero _ l).elim,fun _ _ h => (Nat.not_lt_zero _ (h 0).2.1).elim⟩
  | succ n ih =>
    by_cases e : n % 2 = 0 ↔ b
    · apply settled_flip
      exact highest_step (by tauto) (fun f => ih f _)
    · exact highest_step e (fun f => ih f _)

end Parity
