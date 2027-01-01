module
public import Parity.Regular
public import Parity.RegularCost

@[expose] public section
namespace Parity

variable {S Q O R : Type} {k d b : ℕ} {A : TreeAut S Q O R k d} {t : Tree S}

def RegularTree (t : Tree S) := ∃ m, ∃ G : Generator S (Fin m), unfoldTree G = t

-- A single redirection is shared by all the histories and tests. Both
-- the new root and the successor of each representative must lie below
-- the requested node in all coordinates.
def Foldable (t : Tree S) (P : Tree S → Prop) :=
  ∃ I : Type, Finite I ∧ ∃ score : List Bool → I → ℕ × Ordinal.{0},
    ∀ f : List Bool → List Bool, score (f []) ≤ score [] →
    (∀ l a, score (f (a :: l)) ≤ score (a :: f l)) → P (t ∘ f)

theorem fold_and {P H : Tree S → Prop} (p : Foldable t P) (h : Foldable t H) :
    Foldable t (fun v => P v ∧ H v) := by
  obtain ⟨I,fi,u,a⟩ := p
  obtain ⟨J,fj,v,c⟩ := h
  refine ⟨I ⊕ J,inferInstance,fun l => Sum.elim (u l) (v l),fun f r e =>
    ⟨a f (fun i => r (.inl i)) (fun l d i => e l d (.inl i)),
     c f (fun i => r (.inr i)) (fun l d i => e l d (.inr i))⟩⟩

theorem finite_model {P : Tree S → Prop} (h : Foldable t P) :
    ∃ v, RegularTree v ∧ P v := by
  obtain ⟨I,fi,u,ok⟩ := h
  obtain ⟨m,L,g,down⟩ := finite_floor u
  let G : Generator S (Fin m) := ⟨g [],t ∘ L,fun i d => g (d :: L i)⟩
  exact ⟨unfoldTree G,⟨m,G,rfl⟩,ok (L ∘ memory G) (down [])
    (fun l d => down (d :: L (memory G l)))⟩

def sideRule (A : TreeAut S Q O R k d) (t : Tree S) (b : ℕ) (side : Bool) :=
  if side then dual (blockRule A t b) else blockRule A t b

def Controls (A : TreeAut S Q O R k d) (t : Tree S) (b : ℕ) (side : Bool) :=
  ∃ U, U ([],initial A b) ∧ Region (sideRule A t b side) (d+1) (side = true) U

theorem refuting_region [Nonempty R] {U : AtNode Q k b → Prop}
    (root : U ([],initial A b)) (r : Region (blockRule A t b) (d+1) False U) :
    ¬ D A t b := by
  obtain ⟨B,e,h⟩ := region_builder root r id id (fun _ => rfl)
  intro good
  rw [← e] at good
  obtain ⟨δ,path⟩ := trace_runner good (pack b 0)
  exact h δ path

theorem controls_iff [Nonempty R] (side : Bool) : Controls A t b side ↔ (D A t b ↔ side = true) := by
  cases side with
  | false =>
    simp only [Controls,sideRule,Bool.false_eq_true,↓reduceIte,iff_false]
    exact ⟨fun ⟨_,a,r⟩ => refuting_region a r, fixed_defender⟩
  | true =>
    simp only [Controls,sideRule,↓reduceIte,iff_true]
    constructor
    · rintro ⟨_,root,g⟩
      exact runner_region (by simpa using g) root
    intro yes
    obtain ⟨U,h,p⟩ := positional (blockRule A t b) (d+1) False
    exact ⟨_,fun u => refuting_region u h yes,by simpa using p⟩

theorem side_ranks {X : Type} {side : Bool} {U : X → Prop} {T : Policy X}
    (h : ∀ (x : ℕ → X) (p : ℕ → ℕ),
      (∀ j, U (x j) ∧ p j < d+1 ∧ T (x j) (p j) (x (j+1))) → (Wins p ↔ side = true)) :
    ∃ r : X → Fin (d+2) → Ordinal.{0}, ∀ x p y, U x → p < d+1 → T x p y →
      Progress (p + side.toNat) (r x) (r y) := by
  let F : Policy X := fun x v y => ∃ p < d+1, v = p + side.toNat ∧ T x p y
  have lose : ∀ (x : ℕ → X) (v : ℕ → ℕ),
      (∀ j, U (x j) ∧ v j < d+2 ∧ F (x j) (v j) (x (j+1))) → (Wins v ↔ False) := by
    intro x v path
    choose p lt eq e using fun j => (path j).2.2
    have w := h x p (fun j => ⟨(path j).1,lt j,e j⟩)
    rw [show v = fun j => p j + side.toNat from funext eq]
    cases side with
    | false => simpa using w
    | true =>
      exact iff_false_intro (fun a => (wins_next (p := p) (d := d)
        (fun j => Nat.le_of_lt_succ (lt j))).mp a (w.mpr rfl))
  obtain ⟨r,hr⟩ := progress_ranks lose
  exact ⟨r,fun x p y u lt e => hr _ _ _ u ⟨p,lt,rfl,e⟩⟩

theorem side_move {side : Bool} {f : List Bool → List Bool}
    {l : List Bool} {z : Control Q k b}
    {H K : ℕ → AtNode Q k b → Prop}
    (move : sideRule A t b side (f l,z) H)
    (step : ∀ p < d+1, ∀ a y, H p (a :: f l,y) → K p (a :: l,y)) :
    sideRule A (t ∘ f) b side (l,z) K := by
  classical
  cases side with
  | false =>
    intro o
    obtain ⟨r,h⟩ := move o
    exact ⟨r,fun safe => step _ (A.next _ _ _ _).2.2.1.isLt _ _ (h safe)⟩
  | true =>
    intro contrary
    apply move
    intro o
    obtain ⟨r,h⟩ := contrary o
    exact ⟨r,fun safe ok => h safe (step _ (A.next _ _ _ _).2.2.1.isLt _ _ ok)⟩

set_option maxHeartbeats 800000 in
theorem fold_controls [Fintype Q] {side : Bool} (win : Controls A t b side) :
    Foldable t (fun v => Controls A v b side) := by
  classical
  obtain ⟨U,root,T,h,c,w⟩ := win
  obtain ⟨r,hr⟩ := side_ranks w
  let I := Control Q k b × Fin (d+2)
  let score := fun (l : List Bool) (i : I) => (if U (l,i.1) then (0 : ℕ) else 1,r (l,i.1) i.2)
  refine ⟨I,inferInstance,score,fun f first low => ?_⟩
  have cover : ∀ l l', score l' ≤ score l → ∀ z, U (l,z) → U (l',z) := by
    intro l l' le z u
    have hn := (le (z,0)).1
    by_contra bad
    simp [score,u,bad] at hn
  let rep := fun x : AtNode Q k b => (f x.1,x.2)
  let W := fun x => U (rep x)
  let E : Policy (AtNode Q k b) := fun x p y =>
    W y ∧ Progress (p + side.toNat) (r (rep x)) (r (rep y))
  refine ⟨W,cover _ _ first _ root,E,?_,fun _ _ _ _ _ e => e.1,?_⟩
  · rintro ⟨l,z⟩ u
    refine side_move (f := f) (h _ u) ?_
    intro p lt a y ok
    have nxt := c _ _ _ u lt ok
    refine ⟨cover _ _ (low l a) _ nxt,fun j even le => ?_⟩
    have est := hr _ p _ u lt ok j even le
    have down := (low l a (y,j)).2
    exact ⟨down.trans est.1,fun eq => down.trans_lt (est.2 eq)⟩
  intro x p path
  have loss := progress_loses (fun i => r (rep (x i))) (p := fun i => p i + side.toNat)
    (fun i => by have := (path i).2.1; cases side <;> simp <;> omega)
    (fun i => (path i).2.2.2)
  cases side with
  | false => exact iff_false_intro loss |>.trans (by simp)
  | true =>
    have bd : ∀ j, p j ≤ d := fun j => Nat.le_of_lt_succ (path j).2.1
    exact ⟨fun _ => rfl,fun _ => by_contra fun bad => loss ((wins_next bd).mpr bad)⟩

theorem fold_level [Fintype Q] [Nonempty R] (h : D A t b) :
    Foldable t (fun v => D A v b) := by
  obtain ⟨I,fi,s,ok⟩ := fold_controls ((controls_iff (A := A) (t := t) (b := b) true).mpr ⟨fun _ => rfl,fun _ => h⟩)
  exact ⟨I,fi,s,fun f a e => (controls_iff true).mp (ok f a e) |>.mpr rfl⟩

theorem fold_failure [Fintype Q] [Nonempty R] (h : ¬ D A t b) :
    Foldable t (fun v => ¬ D A v b) := by
  obtain ⟨I,fi,s,ok⟩ := fold_controls ((controls_iff false).mpr (by simpa using h))
  exact ⟨I,fi,s,fun f a e yes => Bool.false_ne_true ((controls_iff false).mp (ok f a e) |>.mp yes)⟩

end Parity
