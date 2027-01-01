module
public import Parity.Positional
public import Parity.Announcement

@[expose] public section
namespace Parity

abbrev BVec (k b : ℕ) := Fin k → Fin (b+1)
abbrev Control (Q : Type) (k b : ℕ) := Q × BVec k b
abbrev AtNode (Q : Type) (k b : ℕ) := List Bool × Control Q k b

variable {S Q O R : Type} {k d b : ℕ} {A : TreeAut S Q O R k d} {t : Tree S}

def unpack (v : BVec k b) : Values k := fun i => (v i).val
def pack (b : ℕ) (v : Values k) : BVec k b := fun i => ⟨min b (v i),Nat.lt_succ_of_le (Nat.min_le_left b (v i))⟩
def initial (A : TreeAut S Q O R k d) (b : ℕ) : Control Q k b := (A.start,pack b 0)

theorem unpack_pack {v : Values k} (h : ∀ i, v i ≤ b) : unpack (pack b v) = v :=
  funext fun i => min_eq_right (h i)

def costAfter (v : BVec k b) (e : Bool × Q × Fin (d+1) × (Fin k → Fin 3)) :=
  vector e.2.2.2 (unpack v)

def childState (v : BVec k b) (e : Bool × Q × Fin (d+1) × (Fin k → Fin 3)) :
    Control Q k b := (e.2.1,pack b (costAfter v e))

-- The cell after an overflowing reply carries no obligation.
def blockRule (A : TreeAut S Q O R k d) (t : Tree S) (b : ℕ) : Rule (AtNode Q k b) :=
  fun x T => ∀ o, ∃ r,
    let e := A.next (t x.1) x.2.1 o r
    (∀ i, costAfter x.2.2 e i ≤ b) → T e.2.2.1.val (e.1 :: x.1,childState x.2.2 e)

def playPoint (A : TreeAut S Q O R k d) (t : Tree S) (b : ℕ) (s : Runner O R)
    (h : List R) : AtNode Q k b :=
  ((location A t s h).1,(location A t s h).2,pack b (total A t s h))

theorem play_step {s : Runner O R} {h : List R} (r : R) (bd : ∀ i, total A t s h i ≤ b) :
    let x := playPoint A t b s h
    let e := edge A t s h r
    costAfter x.2.2 e = total A t s (r::h) ∧
      (e.1 :: x.1,childState x.2.2 e) = playPoint A t b s (r::h) := by
  simp only [playPoint,childState,costAfter,unpack_pack bd,total]
  exact ⟨trivial,rfl⟩

theorem runner_region {D' : AtNode Q k b → Prop}
    (pol : Region (dual (blockRule A t b)) (d+1) (¬ False) D')
    (root : D' ([],initial A b)) : D A t b := by
  classical
  obtain ⟨T,h,c,w⟩ := pol
  have localMove : ∀ x, D' x → ∃ o, ∀ r,
      let e := A.next (t x.1) x.2.1 o r
      (∀ i, costAfter x.2.2 e i ≤ b) ∧ T x e.2.2.1.val (e.1 :: x.1,childState x.2.2 e) := by
    intro x dx
    have l := h x dx
    unfold dual blockRule at l
    dsimp only at l
    push Not at l
    exact l
  obtain ⟨o₀,_⟩ := localMove _ root
  have moves : ∀ x, ∃ o, D' x → ∀ r,
      let e := A.next (t x.1) x.2.1 o r
      (∀ i, costAfter x.2.2 e i ≤ b) ∧ T x e.2.2.1.val (e.1 :: x.1,childState x.2.2 e) := by
    intro x
    by_cases dx : D' x
    · obtain ⟨o,l⟩ := localMove x dx
      exact ⟨o,fun _ => l⟩
    · exact ⟨o₀,fun d' => (dx d').elim⟩
  choose f hf using moves
  let run : List R → AtNode Q k b := List.rec (motive := fun _ => AtNode Q k b)
    ([],initial A b) (fun r _ x =>
      let e := A.next (t x.1) x.2.1 (f x) r
      (e.1 :: x.1,childState x.2.2 e))
  let s : Runner O R := f ∘ run
  have inv : ∀ l, D' (run l) ∧ run l = playPoint A t b s l ∧ ∀ i, total A t s l i ≤ b := by
    intro l
    induction l with
    | nil => exact ⟨root,rfl,fun i => Nat.zero_le _⟩
    | cons r l ih =>
      let e := A.next (t (run l).1) (run l).2.1 (f (run l)) r
      have eq : e = edge A t s l r := by
        change A.next _ _ (s l) _ = _
        rw [ih.2.1]
        rfl
      have z := hf _ ih.1 r
      refine ⟨c _ _ _ ih.1 e.2.2.1.isLt z.2,?_,?_⟩
      · change (e.1 :: (run l).1,childState (run l).2.2 e) = _
        rw [eq,ih.2.1]
        exact (play_step r ih.2.2).2
      · have bound : ∀ i, costAfter (run l).2.2 e i ≤ b := z.1
        rw [eq,ih.2.1,(play_step r ih.2.2).1] at bound
        exact bound
  refine ⟨s,?_,fun h => (inv h).2.2⟩
  intro r
  refine (w (fun j => run (past r j)) _ ?_).mpr (fun a => a)
  intro j
  let l := past r j
  have p := hf _ (inv l).1 (r j)
  let e := A.next (t (run l).1) (run l).2.1 (f (run l)) (r j)
  have eq : edge A t s l (r j) = e := by
    change _ = A.next _ _ (s l) _
    rw [(inv l).2.1]
    rfl
  change D' (run l) ∧ (edge A t s l (r j)).2.2.1.val < _ ∧
    T (run l) (edge A t s l (r j)).2.2.1.val (run (r j :: l))
  rw [eq]
  exact ⟨(inv l).1,e.2.2.1.isLt,p.2⟩

theorem fixed_defender (fail : ¬ D A t b) :
    ∃ U, U ([],initial A b) ∧ Region (blockRule A t b) (d+1) False U := by
  obtain ⟨U,h,g⟩ := positional (blockRule A t b) (d+1) False
  exact ⟨U,by_contra fun hn => fail (runner_region g hn),h⟩

-- One separate height for each even threshold. Edges above the threshold
-- impose no constraint. At the threshold there is a strict decrease.
def Progress {Y : Type*} [Preorder Y] (p : ℕ) (u v : Fin (d+1) → Y) :=
  ∀ j, j.val % 2 = 0 → p ≤ j.val → v j ≤ u j ∧ (p = j.val → v j < u j)

theorem progress_ranks {X : Type} {U : X → Prop} {T : Policy X}
    (h : ∀ (x : ℕ → X) (p : ℕ → ℕ),
      (∀ j, U (x j) ∧ p j < d+1 ∧ T (x j) (p j) (x (j+1))) → (Wins p ↔ False)) :
    ∃ r : X → Fin (d+1) → Ordinal.{0}, ∀ x p y, U x → T x p y → Progress p (r x) (r y) := by
  let B := fun (j : Fin (d+1)) (x y : X) (a : Bool) =>
    j.val % 2 = 0 ∧ U x ∧ ∃ p ≤ j.val, T x p y ∧ (a = true ↔ p = j.val)
  have wf : ∀ j, WellFounded (desc (B j)) := by
    intro j
    apply restart_wf
    intro x a steps often
    choose p le t eq using fun i => (steps i).2.2
    apply (h x p (fun i => ⟨(steps i).2.1,(le i).trans_lt j.isLt,t i⟩)).mp
    refine ⟨j.val,(steps 0).1,⟨0,fun i _ => le i⟩,?_⟩
    intro l
    obtain ⟨i,g,e⟩ := often l
    exact ⟨i,g,(eq i).mp e⟩
  choose r hr using fun j => restart_height _ (wf j)
  refine ⟨fun x j => r j x,fun x p y dx t j even le => ?_⟩
  have z := hr j x y (decide (p = j.val)) ⟨even,dx,p,le,t,by simp⟩
  exact ⟨z.1,fun eq => z.2 (by simp [eq])⟩

theorem progress_loses {Y : Type*} [LinearOrder Y] [WellFoundedLT Y] {p : ℕ → ℕ}
    (r : ℕ → Fin (d+1) → Y) (bound : ∀ i, p i < d+1)
    (h : ∀ i, Progress (p i) (r i) (r (i+1))) : ¬ Wins p := by
  rintro ⟨j,even,⟨l,le⟩,hits⟩
  obtain ⟨a,_,e⟩ := hits 0
  have lt : j < d+1 := e ▸ bound a
  let k : Fin (d+1) := ⟨j,lt⟩
  obtain ⟨m,hm⟩ := constant_tail (fun i => r (l+i) k)
    (fun i => (h (l+i) k even (le _ (by omega))).1)
  obtain ⟨u,lo,eq⟩ := hits (l+m)
  have drop := (h u k even (le _ (by omega))).2 eq
  have atU : r u k = r (l+m) k := by
    simpa only [show l+(m+(u-(l+m))) = u by omega] using hm (u-(l+m))
  have atV : r (u+1) k = r (l+m) k := by
    simpa only [show l+(m+(u+1-(l+m))) = u+1 by omega] using hm (u+1-(l+m))
  exact (ne_of_lt drop) (atV.trans atU.symm)

end Parity
