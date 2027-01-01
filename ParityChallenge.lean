module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Computability.Halting
public import Mathlib.Computability.Primrec.List
public import Mathlib.Computability.Reduce
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Logic.Encodable.Pi
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Order.WellQuasiOrder
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.SetTheory.Ordinal.Rank

@[expose] public section
section   namespace Parity
def Often (P : ℕ → Prop) := ∀ a, ∃ i ≥ a, P i
def Peak (p : ℕ → ℕ) (h : ℕ) :=
  (∃ a, ∀ i ≥ a, p i ≤ h) ∧ Often (fun i => p i = h)
def Wins (p : ℕ → ℕ) := ∃ h, h % 2 = 0 ∧ Peak p h
end Parity   end   section   namespace Parity
abbrev Label (C : Type) (r : ℕ) := Fin (r+1) × (C → Fin 3)
structure Mat (Q L : Type) where
  edge : Q → Q → L → Prop
variable {Q L : Type}
theorem mat_ext {a b : Mat Q L} (h : ∀ p q l, a.edge p q l ↔ b.edge p q l) : a = b := by
  cases a
  cases b
  exact congrArg Mat.mk (funext fun p => funext fun q => funext fun l => propext (h p q l))
instance [Finite Q] [Finite L] : Finite (Mat Q L) :=
  Finite.of_injective Mat.edge (fun a b h => mat_ext (by rw [h]; simp))
variable [SemilatticeSup L] [OrderBot L]
def compose (a b : Mat Q L) : Mat Q L :=
  ⟨fun p q l => ∃ m u v, a.edge p m u ∧ b.edge m q v ∧ l = u ⊔ v⟩
def diag : Mat Q L := ⟨fun p q l => p = q ∧ l = ⊥⟩
instance : Monoid (Mat Q L) where
  mul := compose
  one := diag
  mul_assoc a b c := by
    apply mat_ext
    intro p q l
    constructor
    · rintro ⟨i,_,w,⟨j,u,v,A,B,rfl⟩,C,rfl⟩
      exact ⟨j,u,v ⊔ w,A,⟨i,v,w,B,C,rfl⟩,sup_assoc ..⟩
    · rintro ⟨j,u,_,A,⟨i,v,w,B,C,rfl⟩,rfl⟩
      exact ⟨i,u ⊔ v,w,⟨j,u,v,A,B,rfl⟩,C,(sup_assoc ..).symm⟩
  one_mul a := by
    apply mat_ext
    intro p q l
    constructor
    · rintro ⟨_,_,u,⟨rfl,rfl⟩,e,rfl⟩
      simpa
    · exact fun e => ⟨p,⊥,l,⟨rfl,rfl⟩,e,(bot_sup_eq l).symm⟩
  mul_one a := by
    apply mat_ext
    intro p q l
    constructor
    · rintro ⟨_,u,_,e,⟨rfl,rfl⟩,rfl⟩
      simpa
    · exact fun e => ⟨q,l,⊥,e,⟨rfl,rfl⟩,(sup_bot_eq l).symm⟩
end Parity   end   section   namespace Parity
abbrev Letter (Q C : Type) (r : ℕ) := Mat Q (Label C r)
def updateCounter (a : Fin 3) (x : ℕ) := if a = 2 then 0 else if a = 1 then x+1 else x
variable {Q C : Type} {r n k : ℕ}
def updateAll (u : Label C r) (x : C → ℕ) := fun c => updateCounter (u.2 c) (x c)
end Parity   end   section   namespace Parity
abbrev Digits := ℕ → ℕ
def inc (v : Digits) (i : ℕ) : Digits :=
  fun j => if j < i then v j else if j = i then v i + 1 else 0
def clear (v : Digits) (i : ℕ) : Digits := fun j => if j < i then v j else 0
def cap (k b : ℕ) := (b+1)^k - 1
variable {b k i j : ℕ}
def moveLast (k i j : ℕ) := if j = i then k-1 else if i < j then j-1 else j
structure OrderMap (k : ℕ) where
  pos : Fin k → ℕ
  bound : ∀ a, pos a < k
  inj : Function.Injective pos
def initialOrder (k : ℕ) : OrderMap k := ⟨Fin.val,Fin.isLt,Fin.val_injective⟩
def reorder (o : OrderMap k) (a : Fin k) : OrderMap k where
  pos z := moveLast k (o.pos a) (o.pos z)
  bound z := by
    have := o.bound a
    have := o.bound z
    unfold moveLast
    split_ifs <;> omega
  inj := by
    intro y z eq
    apply o.inj
    have := o.bound a
    have := o.bound y
    have := o.bound z
    simp only [moveLast] at eq
    split_ifs at eq <;> omega
end Parity   end   section   namespace Parity
inductive Action (k : ℕ)
  | idle
  | add (a : Fin k)
  | reset (a : Fin k)
abbrev Step (k : ℕ) := List ℕ × Action k
abbrev Values (k : ℕ) := Fin k → ℕ
variable {b k : ℕ} {o : OrderMap k} {v w : Digits} {A : Action k} {l : List ℕ} {L : List (Step k)}
def act : Action k → Values k → Values k
  | .idle, x => x
  | .add a, x => fun y => if y = a then x a+1 else x y
  | .reset a, x => fun y => if y = a then 0 else x y
def idx (o : OrderMap k) : Action k → ℕ
  | .idle => k
  | .add a | .reset a => o.pos a
def perm (o : OrderMap k) : Action k → OrderMap k
  | .reset a => reorder o a
  | _ => o
def change (o : OrderMap k) (v : Digits) : Action k → Digits
  | .idle => v
  | .add a => inc v (o.pos a)
  | .reset a => clear v (o.pos a)
def allowed (b : ℕ) (o : OrderMap k) (v : Digits) : Action k → Prop
  | .add a => v (o.pos a) < b
  | _ => True
inductive Ticks (b : ℕ) : Digits → List ℕ → Digits → Prop
  | nil {v : Digits} : Ticks b v [] v
  | cons {v w : Digits} {i : ℕ} {l : List ℕ} : v i < b → Ticks b (inc v i) l w → Ticks b v (i :: l) w
inductive Legal (b : ℕ) : OrderMap k → Digits → List (Step k) → Prop
  | nil {o : OrderMap k} {v : Digits} : Legal b o v []
  | cons {o : OrderMap k} {v w : Digits} {l : List ℕ} {A : Action k} {L : List (Step k)} : List.Pairwise (· < ·) l → (∀ i ∈ l, i < idx o A) →
      Ticks b v l w → allowed b o w A → Legal b (perm o A) (change o w A) L →
      Legal b o v ((l,A) :: L)
end Parity   end   section   namespace Parity
variable {k b d : ℕ} {Q S O R : Type}
def code (a : Fin k) (u : Fin 3) : Action k :=
  if u = 2 then .reset a else if u = 1 then .add a else .idle
def vector (u : Fin k → Fin 3) (z : Values k) : Values k :=
  fun a => updateCounter (u a) (z a)
def chain (u : Fin k → Fin 3) (ts : Fin k → List ℕ) (xs : List (Fin k)) : List (Step k) :=
  xs.map fun a => (ts a,code a (u a))
structure TreeAut (S Q O R : Type) (k d : ℕ) where
  start : Q
  next : S → Q → O → R → Bool × Q × Fin (d+1) × (Fin k → Fin 3)
abbrev Tree (S : Type) := List Bool → S
abbrev Runner (O R : Type) := List R → O
def location (A : TreeAut S Q O R k d) (t : Tree S) (s : Runner O R) :
    List R → List Bool × Q
  | [] => ([],A.start)
  | r :: h =>
    let x := location A t s h
    let e := A.next (t x.1) x.2 (s h) r
    (e.1 :: x.1,e.2.1)
def edge (A : TreeAut S Q O R k d) (t : Tree S) (s : Runner O R) (h : List R) (r : R) :=
  let x := location A t s h
  A.next (t x.1) x.2 (s h) r
def total (A : TreeAut S Q O R k d) (t : Tree S) (s : Runner O R) : List R → Values k
  | [] => 0
  | r :: h => vector (edge A t s h r).2.2.2 (total A t s h)
def past {X : Type} (r : ℕ → X) : ℕ → List X
  | 0 => []
  | i+1 => r i :: past r i
def Accept (A : TreeAut S Q O R k d) (t : Tree S) (s : Runner O R) :=
  ∀ r : ℕ → R, Wins (fun i => (edge A t s (past r i) (r i)).2.2.1.val)
def D (A : TreeAut S Q O R k d) (t : Tree S) (b : ℕ) :=
  ∃ s : Runner O R, Accept A t s ∧ ∀ h a, total A t s h a ≤ b
structure Schedule (R : Type) (k : ℕ) where
  before : List R → List ℕ
  after : List R → R → Fin k → List ℕ
def script (A : TreeAut S Q O R k d) (t : Tree S) (s : Runner O R) (T : Schedule R k) :
    List R → List (Step k)
  | [] => []
  | r :: h => script A t s T h ++ (T.before h,Action.idle) ::
    chain (edge A t s h r).2.2.2 (T.after h r) (List.finRange k)
def padded (k : ℕ) (p : ℕ → ℕ) (i : ℕ) :=
  if i % (k+1) = 0 then p (i/(k+1)) else 0
def P (A : TreeAut S Q O R k d) (t : Tree S) (b : ℕ) :=
  ∃ s : Runner O R, ∃ T : Schedule R k,
    (∀ r : ℕ → R, Wins (padded k (fun i => (edge A t s (past r i) (r i)).2.2.1.val))) ∧
    ∀ h, Legal b (initialOrder k) 0 (script A t s T h)
end Parity   end   section   namespace Parity
abbrev Cells (Q O R I : Type) := Q → I → O → R × I
abbrev Ann (S Q O R I : Type) := S × Cells Q O R I
abbrev Builder (S Q O R I : Type) := Tree (Ann S Q O R I)
abbrev Inspector (S Q O R I : Type) := List (Ann S Q O R I) → Bool
variable {S Q O R I : Type} {k d n : ℕ} {A : TreeAut S Q O R k d} {B : Builder S Q O R I} {i₀ : I}
def letters (B : Builder S Q O R I) (δ : ℕ → Bool) (j : ℕ) := B (past δ j)
def lookup (A : TreeAut S Q O R k d) (a : Ann S Q O R I) (q : Q) (i : I) (o : O) :=
  let r := a.2 q i o
  (A.next a.1 q o r.1,r.2)
def Success (A : TreeAut S Q O R k d) (i₀ : I) (n : ℕ)
    (α : ℕ → Ann S Q O R I) (δ : ℕ → Bool) :=
  ∃ (q : ℕ → Q) (i : ℕ → I) (o : ℕ → O) (v : ℕ → Values k),
    q 0 = A.start ∧ i 0 = i₀ ∧ v 0 = 0 ∧
    (∀ j, let r := lookup A (α j) (q j) (i j) (o j)
          δ j = r.1.1 ∧ q (j+1) = r.1.2.1 ∧ i (j+1) = r.2 ∧
          v (j+1) = vector r.1.2.2.2 (v j) ∧ ∀ c, v j c ≤ n) ∧
    Wins (fun j => (lookup A (α j) (q j) (i j) (o j)).1.2.2.1.val)
def follows (B : Builder S Q O R I) (σ : Inspector S Q O R I) (δ : ℕ → Bool) :=
  ∀ j, δ j = σ (past (letters B δ) (j+1))
def J (A : TreeAut S Q O R k d) (i₀ : I) (n : ℕ) :=
  ∃ σ : Inspector S Q O R I, ∀ B δ, follows B σ δ → Success A i₀ n (letters B δ) δ
end Parity   end   section   namespace Parity
abbrev Rule (X : Type) := X → (ℕ → X → Prop) → Prop
abbrev Policy (X : Type) := X → ℕ → X → Prop
variable {X : Type} {n : ℕ} {g : Rule X} {b : Prop} {D : X → Prop}
def Region (g : Rule X) (n : ℕ) (b : Prop) (D : X → Prop) :=
  ∃ T : Policy X, (∀ x, D x → g x (T x)) ∧
    (∀ x p y, D x → p < n → T x p y → D y) ∧
    ∀ (x : ℕ → X) (p : ℕ → ℕ),
      (∀ j, D (x j) ∧ p j < n ∧ T (x j) (p j) (x (j+1))) → (Wins p ↔ b)
end Parity   end   section   namespace Parity
abbrev BVec (k b : ℕ) := Fin k → Fin (b+1)
abbrev Control (Q : Type) (k b : ℕ) := Q × BVec k b
abbrev AtNode (Q : Type) (k b : ℕ) := List Bool × Control Q k b
variable {S Q O R : Type} {k d b : ℕ}
def unpack (v : BVec k b) : Values k := fun i => (v i).val
def pack (b : ℕ) (v : Values k) : BVec k b := fun i => ⟨min b (v i),Nat.lt_succ_of_le (Nat.min_le_left b (v i))⟩
def costAfter (v : BVec k b) (e : Bool × Q × Fin (d+1) × (Fin k → Fin 3)) :=
  vector e.2.2.2 (unpack v)
def childState (v : BVec k b) (e : Bool × Q × Fin (d+1) × (Fin k → Fin 3)) :
    Control Q k b := (e.2.1,pack b (costAfter v e))
def Progress {Y : Type*} [Preorder Y] (p : ℕ) (u v : Fin (d+1) → Y) :=
  ∀ j, j.val % 2 = 0 → p ≤ j.val → v j ≤ u j ∧ (p = j.val → v j < u j)
end Parity   end   section   namespace Parity
structure Rounds (X L Y : Type) (d : ℕ) where
  init : X
  step : X → L → Y → X × Fin (d+1)
variable {X L Y : Type} {d : ℕ}
def exchange (G : Rounds X L Y d) : Rounds X (L → Y) L (d+1) :=
  ⟨G.init,fun x f a => let e := G.step x a (f a); (e.1,e.2.succ)⟩
abbrev Plan (X L : Type) (d : ℕ) [Fintype X] :=
  (X → Bool) × (X → L) × (X → Fin (d+1) → Fin (Fintype.card X + 1))
variable [Fintype X] {G : Rounds X L Y d}
def ValidPlan (G : Rounds X L Y d) (P : Plan X L d) :=
  P.1 G.init = true ∧ ∀ x, P.1 x = true → ∀ b,
    let e := G.step x (P.2.1 x) b
    P.1 e.1 = true ∧ Progress e.2.val (P.2.2 x) (P.2.2 e.1)
instance checkPlan [Fintype Y] (G : Rounds X L Y d) :
    DecidablePred (ValidPlan G) := by
  intro P
  unfold ValidPlan Progress
  dsimp only
  infer_instance
end Parity   end   section   namespace Parity
structure ND (S P U : Type) (l h : ℕ) where
  init : P
  transition : S → P → U → Bool → P × Fin (h+1) × (Fin l → Fin 3)
variable {S Q O R I Z U : Type} {k d n m l h : ℕ} {G : ND S Z U l h}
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
end Parity   end   section   namespace Parity
variable {k d n : ℕ}
def markCap (V : ℕ) : ℕ → ℕ → ℕ
  | 0, b => b
  | j+1, b => 3*V*(markCap V j b+1)
def responseCap : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, n => n
  | k+1,W,d,n => markCap ((d+1)*W) (d+1) (responseCap k ((d+1)*W) d n)
def copies : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | k+1,W,d =>
    let V := (d+1)*W
    (d+1)*((3*(2^V-1))^(d+1)*(2*copies k V d))
def H (k W d n : ℕ) := if k = 0 then n else cap k (responseCap k W d n)
end Parity   end   section   namespace Parity
variable {S Q O R Z U I : Type} {k d m n W : ℕ}
def alternate (G : ND S Q O k d) : TreeAut S Q O Bool k d :=
  ⟨G.init,fun a q o r => (r,G.transition a q o r)⟩
end Parity   end   section   namespace Parity
variable {X : Type} [Fintype X]
abbrev Recent (X : Type) := X → Finset X
variable [DecidableEq X]
def remember (m : Recent X) (x : X) : Recent X :=
  fun y => if x = y then ∅ else insert x (m y)
def window (m : Recent X) (x : X) := insert x (m x)
def recColour (test : Finset X → Prop) [DecidablePred test] (s : Finset X) :=
  2 * s.card + if test s then 0 else 1
end Parity   end   section   namespace Parity   open scoped Classical
structure Flow (X : Type) where
  src : X → Prop
  dst : X → Prop
  edge : X → X → Prop
  hit : X → Prop
  cut : Prop
  srcD : DecidablePred src
  dstD : DecidablePred dst
  edgeD : DecidableRel edge
  hitD : DecidablePred hit
  cutD : Decidable cut
attribute [instance] Flow.srcD Flow.dstD Flow.edgeD Flow.hitD Flow.cutD
variable {X : Type} [Fintype X]
abbrev Age (X : Type) [Fintype X] := X → Fin (Fintype.card X+1)
def unused (X : Type) [Fintype X] : Age X := fun _ => ⟨Fintype.card X,Nat.lt_succ_self _⟩
def origins (a : Age X) (w : Flow X) (y : X) : Finset ℕ :=
  insert (Fintype.card X)
    ((Finset.univ.filter fun x => w.src x ∧ w.edge x y).image fun x => (a x).val)
def senior (a : Age X) (w : Flow X) (y : X) :=
  (origins a w y).min' (by exact ⟨_,Finset.mem_insert_self _ _⟩)
def assigned (a : Age X) (w : Flow X) (y : X) :=
  senior a w y < Fintype.card X ∨ w.hit y
def green (a : Age X) (w : Flow X) :=
  (∃ y, w.dst y) ∧ ∀ y, w.dst y → assigned a w y
def ordinalIndex (f : X → ℕ) (x : X) :=
  ((Finset.univ.image f).filter fun i => i < f x).card
theorem ordinal_bound (f : X → ℕ) (x : X) :
    ordinalIndex f x ≤ f x ∧ ordinalIndex f x < Fintype.card X := by
  refine ⟨?_,?_⟩
  · have le : ((Finset.univ.image f).filter fun i => i < f x) ⊆ Finset.range (f x) :=
      fun i h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2
    simpa only [ordinalIndex,Finset.card_range] using Finset.card_le_card le
  · apply lt_of_lt_of_le _ (Finset.card_image_le (s := Finset.univ) (f := f))
    apply Finset.card_lt_card
    refine ⟨Finset.filter_subset _ _,fun h => ?_⟩
    exact lt_irrefl _ (Finset.mem_filter.mp (h (Finset.mem_image_of_mem f
      (Finset.mem_univ x)))).2
instance assignedD (a : Age X) (w : Flow X) (y : X) : Decidable (assigned a w y) := by
  unfold assigned
  infer_instance
instance greenD (a : Age X) (w : Flow X) : Decidable (green a w) := by
  unfold green
  infer_instance
def advanceAge (a : Age X) (w : Flow X) : Age X :=
  fun y => if ¬ w.cut ∧ ¬ green a w ∧ w.dst y ∧ assigned a w y then
    ⟨ordinalIndex (senior a w) y,Nat.lt_succ_of_lt (ordinal_bound _ _).2⟩ else unused X y
variable {a : Age X} {w : Flow X} {x y : X}
def childFlow (j : Fin (Fintype.card X)) (a : Age X) (w : Flow X) : Flow X :=
  ⟨fun x => w.src x ∧ (a x).val = j.val,fun y => w.dst y ∧ (advanceAge a w y).val = j.val,
    w.edge,w.hit,w.cut ∨ ∃ y, w.dst y ∧ (advanceAge a w y).val = j.val ∧ senior a w y ≠ j.val,
    fun _ => inferInstance,fun _ => inferInstance,w.edgeD,w.hitD,by infer_instance⟩
end Parity   end   section   namespace Parity   open scoped Classical
variable {A X : Type} {d : ℕ}
def guessPeak (move : A → X → X → Fin (d+1) → Prop) (j : Fin (d+1)) (a : A)
    (x y : X × Bool × Bool) :=
  ∃ p, move a x.1 y.1 p ∧ (x.2.1 = true → y.2.1 = true) ∧
    (y.2.1 = true → p.val ≤ j.val) ∧
    (y.2.2 = true ↔ y.2.1 = true ∧ p = j ∧ j.val%2 = 0)
end Parity   end   section   namespace Parity
variable {S Q O R I : Type} {k d n : ℕ} {A : TreeAut S Q O R k d}
def emit (p : Fin (d+1)) (u : Fin k → Fin 3) : Label (Fin k) (d+1) := (p.succ,u)
def privateLetter (A : TreeAut S Q O R k d) (a : Ann S Q O R I) (b : Bool) :
    Letter (Q × I) (Fin k) (d+1) :=
  ⟨fun x y l => ∃ o, let r := lookup A a x.1 x.2 o
    b = r.1.1 ∧ y.1 = r.1.2.1 ∧ y.2 = r.2 ∧ l = emit r.1.2.2.1 r.1.2.2.2⟩
end Parity   end   section   namespace Parity
variable {S Q O R Z U V : Type} {k d b l e : ℕ}
def RegularLanguage (C : Set (Tree S)) :=
  ∃ (Z U V : Type) (e : ℕ), Finite Z ∧ Finite U ∧ Finite V ∧ Nonempty U ∧ Nonempty V ∧
    ∃ B : TreeAut S Z U V 0 e, ∀ t, t ∈ C ↔ D B t 0
end Parity   end   section   namespace Parity
variable {A S T : Type}
variable {M : Type} [Monoid M]
abbrev PartState (M : Type) := M × Bool
abbrev JoinState (M : Type) (S : Type) := S × Finset (PartState M)
abbrev TestState (M : Type) :=
  JoinState M (JoinState M (JoinState M (JoinState M (PartState M))))
end Parity   end   section   namespace Parity
variable {e N n K L w b c : ℕ}
def domainWidth (K w : ℕ) := 3*(2^w-1)*K
end Parity   end   section   namespace Parity
variable {N n K L h d e W j : ℕ}
def markWidth (V j K : ℕ) := (3*(2^V-1))^j * K
theorem mark_width_pos (w : 0 < W) (k : 0 < K) (j : ℕ) :
    0 < markWidth W j K ∧ markWidth W j K ≤ markWidth W (j+1) K ∧
    markWidth W (j+1) K = domainWidth (markWidth W j K) W := by
  have two : 2 ≤ 2^W := Nat.pow_le_pow_right (n := 2) (Nat.zero_lt_succ 1) w
  have t : 0 < 3*(2^W-1) := Nat.mul_pos (Nat.zero_lt_succ 2) (Nat.sub_pos_of_lt (Nat.lt_of_succ_le two))
  have eq : markWidth W (j+1) K = domainWidth (markWidth W j K) W := by
    unfold domainWidth markWidth
    rw [Nat.pow_succ',Nat.mul_assoc]
  exact ⟨Nat.mul_pos (Nat.pow_pos t) k,eq.symm ▸
    (show markWidth W j K ≤ domainWidth (markWidth W j K) W from Nat.le_mul_of_pos_left _ t),eq⟩
theorem copies_pos (w : 0 < W) (h d : ℕ) : 0 < copies h W d := by
  induction h generalizing W with
  | zero => exact Nat.zero_lt_one
  | succ h ih =>
    have q := Nat.mul_pos (Nat.succ_pos d) w
    exact Nat.mul_pos (Nat.succ_pos d) (mark_width_pos q (Nat.mul_pos (by decide : 0 < 2)
      (ih q)) (d+1)).1
end Parity   end   section   namespace Parity
abbrev Addr := List (Option Bool)
structure Site (Q : Type) (k : ℕ) where
  node : Addr
  state : Q
  order : OrderMap k
  todo : List (Action k)
  size : todo.length ≤ k
variable {S Q O R : Type} {k d N n K : ℕ}
def idleSite (v : Addr) (q : Q) (o : OrderMap k) : Site Q k := ⟨v,q,o,[],Nat.zero_le _⟩
def orderIndex (o : OrderMap k) : Fin k → Fin k := fun a => ⟨o.pos a,o.bound a⟩
def actionIndex (a : Action k) : Option (Bool × Fin k) :=
  Action.casesOn (motive := fun _ => Option (Bool × Fin k)) a
    none (fun i => some (true,i)) (fun i => some (false,i))
abbrev SiteIndex (Q : Type) (k : ℕ) :=
  Q × (Fin k → Fin k) × (Fin k → Option (Option (Bool × Fin k)))
def siteIndex (x : Site Q k) : SiteIndex Q k :=
  (x.state,orderIndex x.order,fun i => x.todo[i.val]?.map actionIndex)
def serialWidth (Q : Type) [Fintype Q] (k : ℕ) := Fintype.card (SiteIndex Q k)
end Parity   end   section   namespace Parity
variable {S Q O R Y : Type} {k d n W : ℕ} {A : TreeAut S Q O R k d}
variable [Fintype Q]
def slotCount (Q : Type) [Fintype Q] (k d : ℕ) :=
  if k = 0 then 1 else serialWidth Q k * copies k (serialWidth Q k) d
theorem slot_pos (A : TreeAut S Q O R k d) : 0 < slotCount Q k d := by
  have nonempty : Nonempty (SiteIndex Q k) :=
    ⟨siteIndex (idleSite [] A.start (initialOrder k))⟩
  have w : 0 < serialWidth Q k := Fintype.card_pos
  unfold slotCount
  split
  · exact Nat.zero_lt_one
  · exact Nat.mul_pos w (copies_pos w _ _)
def rootSlot (A : TreeAut S Q O R k d) : Fin (slotCount Q k d) := ⟨0,slot_pos A⟩
end Parity   end   section   namespace Parity   open scoped Classical
variable {M : Type} [Monoid M]
abbrev GroupState (M : Type) := Option (Bool × M) × Bool
end Parity   end   section   namespace Parity
abbrev Bits (Q L : Type) := Q → Q → L → Bool
variable {Q L : Type}
def interpret (b : Bits Q L) : Mat Q L := ⟨fun p q u => b p q u = true⟩
theorem interpret_injective : Function.Injective (interpret (Q := Q) (L := L)) := by
  intro a b e
  funext p q u
  have eq := congrArg (fun m : Mat Q L => m.edge p q u) e
  exact Bool.eq_iff_iff.mpr (Iff.of_eq eq)
variable [Fintype Q] [Fintype L] [DecidableEq Q] [DecidableEq L] [SemilatticeSup L] [OrderBot L]
def bitUnit : Bits Q L := fun p q u => decide (p = q ∧ u = ⊥)
def bitProd (a b : Bits Q L) : Bits Q L :=
  fun p q l => decide (∃ z u v, a p z u = true ∧ b z q v = true ∧ l = u ⊔ v)
omit [Fintype Q] [Fintype L] in
theorem unit_spec : interpret (bitUnit (Q := Q) (L := L)) = 1 := by
  apply mat_ext
  intro p q u
  exact decide_eq_true_iff
omit [DecidableEq Q] in
theorem bit_product (a b : Bits Q L) : interpret (bitProd a b) = interpret a * interpret b := by
  apply mat_ext
  intro p q u
  exact decide_eq_true_iff
structure BinaryMat (Q L : Type) where
  bits : Bits Q L
def decode (x : BinaryMat Q L) := interpret x.bits
omit [Fintype Q] [Fintype L] [DecidableEq Q] [DecidableEq L] [SemilatticeSup L] [OrderBot L] in
theorem decode_injective : Function.Injective (decode (Q := Q) (L := L)) := by
  rintro ⟨a⟩ ⟨b⟩ e
  exact congrArg BinaryMat.mk (interpret_injective e)
def binaryEquiv (Q L : Type) : Bits Q L ≃ BinaryMat Q L :=
  ⟨BinaryMat.mk,BinaryMat.bits,fun _ => rfl,fun _ => rfl⟩
instance binaryFinite : Fintype (BinaryMat Q L) := Fintype.ofEquiv _ (binaryEquiv Q L)
instance binaryEq : DecidableEq (BinaryMat Q L) :=
  fun a b => decidable_of_iff (a.bits = b.bits)
    ⟨fun e => congrArg BinaryMat.mk e,congrArg BinaryMat.bits⟩
instance binaryMonoid : Monoid (BinaryMat Q L) where
  one := ⟨bitUnit⟩
  mul a b := ⟨bitProd a.bits b.bits⟩
  one_mul a := decode_injective (show interpret (bitProd bitUnit a.bits) = interpret a.bits by
    rw [bit_product,unit_spec,one_mul])
  mul_one a := decode_injective (show interpret (bitProd a.bits bitUnit) = interpret a.bits by
    rw [bit_product,unit_spec,mul_one])
  mul_assoc a b c := decode_injective (show interpret (bitProd (bitProd a.bits b.bits) c.bits) =
      interpret (bitProd a.bits (bitProd b.bits c.bits)) by simp only [bit_product,mul_assoc])
variable {C : Type} [Fintype C] [DecidableEq C]
def derivedBound (Q C : Type) [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C]
    (r q m : ℕ) := 2*(m+1)*
      (max (3*(q+1)) (5^(Fintype.card (BinaryMat Q (Label C r))^2)+1))^m
end Parity   end   section   namespace Parity
abbrev Snapshot (M : Type) := M × Bool × (M × M × M → TestState M)
end Parity   end   section   namespace Parity   open scoped Classical
abbrev Device (M : Type) (m : ℕ) := Fin m → Snapshot M
end Parity   end   section   namespace Parity
structure Machine (A : Type) where
  X : Type
  Y : Type
  fx : Fintype X
  fy : Fintype Y
  dx : DecidableEq X
  dy : DecidableEq Y
  start : X
  step : X → A → X
  out : X → A → Y
  accept : Finset Y → Bool
attribute [instance] Machine.fx Machine.fy Machine.dx Machine.dy
variable {A B X J : Type}
abbrev preMachine [Fintype X] [DecidableEq X] (x : X) (f : X → A → X) (a : X → A → B)
    (M : Machine B) : Machine A :=
  ⟨X × M.X,M.Y,inferInstance,inferInstance,inferInstance,inferInstance,(x,M.start),
    fun s b => (f s.1 b,M.step s.2 (a s.1 b)),fun s b => M.out s.2 (a s.1 b),M.accept⟩
abbrev pairMachine (M N : Machine A) (join : Bool → Bool → Bool) : Machine A :=
  ⟨M.X × N.X,M.Y × N.Y,inferInstance,inferInstance,inferInstance,inferInstance,
    (M.start,N.start),fun s b => (M.step s.1 b,N.step s.2 b),
    fun s b => (M.out s.1 b,N.out s.2 b),
    fun t => join (M.accept (t.image Prod.fst)) (N.accept (t.image Prod.snd))⟩
abbrev someMachine [Fintype J] [DecidableEq J] (a : J → A → B) (M : Machine B) : Machine A :=
  ⟨J → M.X,J → M.Y,inferInstance,inferInstance,inferInstance,inferInstance,
    fun _ => M.start,fun x u j => M.step (x j) (a j u),fun x u j => M.out (x j) (a j u),
    fun t => decide (∃ j, M.accept (t.image (fun f => f j)) = true)⟩
abbrev flash [Fintype X] [DecidableEq X] (x : X) (f : X → A → X) (p : X → A → Bool) :
    Machine A := ⟨X,Bool,inferInstance,inferInstance,inferInstance,inferInstance,x,f,p,
      fun t => decide (true ∈ t)⟩
end Parity   end   section   namespace Parity
variable {A X : Type} [Fintype X] [DecidableEq X]
def flowMachine (X : Type) [Fintype X] [DecidableEq X] (n : ℕ) : Machine (Flow X) :=
  Nat.rec
    ⟨Unit,Unit,inferInstance,inferInstance,inferInstance,inferInstance,
      (),fun _ _ => (),fun _ _ => (),fun _ => false⟩
    (fun _ rec =>
      let sub := preMachine (unused X) advanceAge (fun a w j => childFlow j a w)
        (someMachine (fun j (f : Fin (Fintype.card X) → Flow X) => f j) rec)
      let hit := flash (unused X) advanceAge (fun a w => decide (green a w))
      let cut := flash () (fun _ _ => ()) (fun _ (w : Flow X) => decide w.cut)
      pairMachine cut (pairMachine hit sub (· || ·)) (fun a b => !a && b))
    n
abbrev BuchiInput (X : Type) := (X → X → Bool) × (X → Bool)
def reachable (s : Finset X) (a : BuchiInput X) :=
  Finset.univ.filter fun y => ∃ x ∈ s, a.1 x y = true
def track (s : Finset X) (a : BuchiInput X) : Flow X :=
  ⟨fun x => x ∈ s,fun x => x ∈ reachable s a,fun x y => a.1 x y = true,fun x => a.2 x = true,
    False,fun _ => inferInstance,fun _ => inferInstance,fun _ _ => inferInstance,
    fun _ => inferInstance,inferInstance⟩
def buchiMachine (start : X) : Machine (BuchiInput X) :=
  preMachine {start} reachable track (flowMachine X (Fintype.card X))
end Parity   end   section   namespace Parity
variable {A B X : Type}
abbrev Memory (M : Machine A) := M.X × Recent M.Y
abbrev levelsOf (M : Machine A) := 2*Fintype.card M.Y+1
theorem compileGame_bd {X : Type} [Fintype X] (t : Finset X → Prop) [inst : DecidablePred t]
    (s : Finset X) : 2 * s.card + (if t s then 0 else 1) < 2 * Fintype.card X + 1 + 1 :=
  Nat.lt_succ_of_le (Nat.add_le_add (Nat.mul_le_mul_left 2 (Finset.card_le_univ s))
    (by by_cases h : t s <;> simp [h]))
def compileGame (M : Machine (A × B)) : Rounds (Memory M) A B (levelsOf M) :=
  let t := fun s => M.accept s = true
  have bd : ∀ m y, recColour t (window m y) < levelsOf M+1 := fun m y => compileGame_bd t (window m y)
  ⟨(M.start,fun _ => ∅),fun x a b =>
    let y := M.out x.1 (a,b)
    ((M.step x.1 (a,b),remember x.2 y),⟨recColour t (window x.2 y),bd _ _⟩)⟩
variable [Fintype X]
variable [Fintype A] [DecidableEq A] [Fintype B]
def winningPlans (M : Machine (A × B)) :=
  Finset.univ.filter (ValidPlan (exchange (compileGame M)))
def decideGame (M : Machine (A × B)) := decide ((winningPlans M).Nonempty)
end Parity   end   section   namespace Parity
variable {A X Q C : Type} {d r : ℕ}
def parityMachine [DecidableEq X] [Fintype X] (start : X)
    (move : A → X → X → Fin (d+1) → Prop) (dec : ∀ a x y j, Decidable (move a x y j)) :
    Machine A :=
  let graph := fun j a (x y : X × Bool × Bool) =>
    @decide (guessPeak move j a x y) (by
      unfold guessPeak
      let _ := dec
      infer_instance)
  someMachine (fun (j : Fin (d+1)) a => (graph j a,fun x : X × Bool × Bool => x.2.2))
    (buchiMachine (start,false,false))
abbrev CappedPath (Q C : Type) (n : ℕ) := Q × (C → Fin (n+1))
def cappedMove (letter : A → Letter Q C r) (n : ℕ) (a : A)
    (x y : CappedPath Q C n) (j : Fin (r+1)) :=
  ∃ l, (letter a).edge x.1 y.1 l ∧ j.val = l.1.val - 1 ∧
    (fun c => (y.2 c).val) = updateAll l (fun c => (x.2 c).val)
variable [Fintype Q] [DecidableEq Q] [Fintype C] [DecidableEq C]
def capMachine (p : Q) (letter : A → Letter Q C r)
    (ed : ∀ a x y l, Decidable ((letter a).edge x y l)) (n : ℕ) : Machine A :=
  parityMachine (p,fun _ => 0) (cappedMove letter n) (by
    intro a x y j
    unfold cappedMove
    let _ := ed
    infer_instance)
end Parity   end   section   namespace Parity
variable {X J K : Type}
abbrev Signal (X J K : Type) := Bool × (J → Bool × Bool) × (K → BuchiInput X)
def persist : Machine Bool := flash true (· && ·) (fun b _ => b)
def streetFailure : Machine (Bool × Bool) :=
  pairMachine (flash () (fun _ _ => ()) (fun _ a => a.2))
    (flash () (fun _ _ => ()) (fun _ a => a.1)) (fun a b => !a && b)
end Parity   end   section   namespace Parity
variable {A X J K : Type}
variable [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
def guardedSignal (x : X) (J K : Type) [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    (G : Machine A) : Machine (A × Signal X J K) :=
  pairMachine (someMachine (fun j s => s.2.2.1 j) streetFailure)
    (pairMachine (preMachine () (fun _ _ => ()) (fun _ s => s.2.1) persist)
      (pairMachine (preMachine () (fun _ _ => ()) (fun _ s => s.1) G)
        (someMachine (fun k s => s.2.2.2 k) (buchiMachine x)) (fun a b => !a || b))
      (· && ·)) (fun a b => !a && b)
open scoped Classical
variable {Q C : Type} {r m : ℕ}
abbrev BitLetter (Q C : Type) (r : ℕ) := BinaryMat Q (Label C r)
end Parity   end   section   namespace Parity
set_option synthInstance.maxSize 65536
variable {M N : Type}
abbrev InputState (Q C : Type) (r m : ℕ) := Device (BitLetter Q C r) m × (Fin m → Bool)
abbrev PublicSymbol (Q C : Type) (r m : ℕ) :=
  Signal (GroupState (BitLetter Q C r)) (Fin m) (Fin m × Q)
variable {A B Q C : Type} {r m : ℕ} [DecidableEq (Letter Q C r)]
variable [Fintype Q] [DecidableEq Q] [Fintype C] [DecidableEq C]
def readSignals (Q C : Type) [Fintype Q] [DecidableEq Q] [Fintype C] [DecidableEq C]
    (r m : ℕ) (G : Machine (A × B)) : Machine ((A × B) × PublicSymbol Q C r m) :=
  guardedSignal (X := GroupState (BitLetter Q C r)) (none,false) (Fin m) (Fin m × Q) G
instance deviceDecide [DecidableEq M] [Fintype M] : DecidableEq (Device M m) := by
  unfold Device Snapshot TestState JoinState PartState
  infer_instance
instance inputFinite : Fintype (InputState Q C r m) := by
  unfold InputState Device Snapshot TestState JoinState PartState BitLetter
  infer_instance
end Parity   end   section   namespace Parity
set_option synthInstance.maxSize 65536
variable {A B Q C : Type} {r m : ℕ}
variable [Fintype Q] [DecidableEq Q] [Fintype C] [DecidableEq C]
def strategySize (Q C : Type) [Fintype Q] [DecidableEq Q] [Fintype C] [DecidableEq C]
    (r m : ℕ) (G : Machine (A × B)) :=
  let D := readSignals Q C r m G
  Fintype.card ((InputState Q C r m × D.X) × Recent D.Y)
def classBudget (Q C : Type) [Fintype Q] [DecidableEq Q] [Fintype C] [DecidableEq C] (r : ℕ) :=
  Fintype.card (BitLetter Q C r)
def wordCutoff (Q C : Type) [Fintype Q] [DecidableEq Q] [Fintype C] [DecidableEq C]
    (r : ℕ) (G : Machine (A × B)) :=
  let t := classBudget Q C r
  derivedBound Q C r (strategySize Q C r t G) t
end Parity   end   section   namespace Parity
variable {A B Q C : Type} {r : ℕ} [Fintype Q] [DecidableEq Q] [Fintype C] [DecidableEq C]
def wordMachine (p : Q) (letter : A × B → Letter Q C r)
    (ed : ∀ a x y l, Decidable ((letter a).edge x y l)) (G : Machine (A × B)) :=
  pairMachine G (capMachine p letter ed (wordCutoff Q C r G)) (fun a b => !a || b)
variable [Fintype A] [DecidableEq A] [Fintype B]
def decideWord (p : Q) (letter : A × B → Letter Q C r)
    (ed : ∀ a x y l, Decidable ((letter a).edge x y l)) (G : Machine (A × B)) :=
  decideGame (wordMachine p letter ed G)
def trueGuard (A : Type) : Machine A :=
  ⟨Unit,Unit,inferInstance,inferInstance,inferInstance,inferInstance,
    (),fun _ _ => (),fun _ _ => (),fun _ => true⟩
end Parity   end   section   namespace Parity
variable {S Q O R I : Type} {k d : ℕ}
def treeLetter (A : TreeAut S Q O R k d) (a : Ann S Q O R I × Bool) :=
  privateLetter A a.1 a.2
variable [Fintype Q] [DecidableEq Q] [Fintype O]
def treeEdges [DecidableEq I] (A : TreeAut S Q O R k d) (a : Ann S Q O R I × Bool)
    (x y : Q × I) (l : Label (Fin k) (d+1)) : Decidable ((treeLetter A a).edge x y l) := by
  change Decidable (∃ o, let z := lookup A a.1 x.1 x.2 o
    a.2 = z.1.1 ∧ y.1 = z.1.2.1 ∧ y.2 = z.2 ∧ l = emit z.1.2.2.1 z.1.2.2.2)
  exact inferInstanceAs (Decidable (∃ o, a.2 = (lookup A a.1 x.1 x.2 o).1.1 ∧
    y.1 = (lookup A a.1 x.1 x.2 o).1.2.1 ∧ y.2 = (lookup A a.1 x.1 x.2 o).2 ∧
    l = emit (lookup A a.1 x.1 x.2 o).1.2.2.1 (lookup A a.1 x.1 x.2 o).1.2.2.2))
abbrev Slots (Q : Type) [Fintype Q] (k d : ℕ) := Fin (slotCount Q k d)
def testAll (S Q O R : Type) [Fintype Q] (k d : ℕ) :=
  trueGuard (Ann S Q O R (Slots Q k d) × Bool)
def treeCutoff (_A : TreeAut S Q O R k d) :=
  H k (serialWidth Q k) d
    (wordCutoff (Q × Slots Q k d) (Fin k) (d+1) (testAll S Q O R k d))
variable [Fintype S] [DecidableEq S] [DecidableEq O] [Fintype R] [DecidableEq R]
set_option synthInstance.maxSize 65536
def boundedTree (A : TreeAut S Q O R k d) :=
  decideWord (A.start,rootSlot A) (treeLetter A) (treeEdges A) (testAll S Q O R k d)
def uniformWitness (A : TreeAut S Q O R k d) : Option ℕ :=
  if boundedTree A then some (treeCutoff A) else none
variable [Nonempty R]
theorem uniform_boundedness (A : TreeAut S Q O R k d) :
    (uniformWitness A = none ↔ ¬ ∃ n, ∀ t, D A t n) ∧
    ∀ n, uniformWitness A = some n → ∀ t, D A t n := by sorry
end Parity   end   section   namespace Parity
inductive Turn (Z : Type) where
  | done : Z → Turn Z
  | ask : Bool → Turn Z → Turn Z → Turn Z
variable {Z : Type} {N : ℕ}
def span : Turn Z → ℕ
  | .done _ => 0
  | .ask _ l r => span l + span r + 1
def forceTurn (side : Bool) (u : Z → Prop) : Turn Z → Prop
  | .done z => u z
  | .ask s l r => if s = side then forceTurn side u l ∨ forceTurn side u r
      else forceTurn side u l ∧ forceTurn side u r
def turnResult (f : Bool → ℕ → Bool) (i : ℕ) : Turn Z → Z
  | .done z => z
  | .ask s l r => if f s i then turnResult f (i+1) l else turnResult f (i+1+span l) r
abbrev TurnPlan (N : ℕ) := Fin N → Bool
def playTurn (t : Turn Z) (a b : TurnPlan N) : Z :=
  turnResult (fun s i => if h : i < N then (if s then a else b) ⟨i,h⟩ else false) 0 t
end Parity   end   section   namespace Parity
variable {k d n : ℕ} {S Q O R : Type}
abbrev Command (k : ℕ) := Action k ⊕ Fin k
def execute (b : Fin k → Bool) (n : ℕ) (v : Values k) : List (Command k) → Option (Values k)
  | [] => some v
  | .inl u :: xs => execute b n (act u v) xs
  | .inr i :: xs => if decide (v i ≤ n) = b i then execute b n v xs else none
structure Mixed (S Q O R : Type) (k d : ℕ) where
  start : Q
  upper : Fin k → Bool
  next : S → Q → O → R → Bool × Q × Fin (d+1) × List (Command k)
def mixedPlain (A : Mixed S Q O R k d) : TreeAut S Q O R 0 d :=
  ⟨A.start,fun a q o r =>
    let e := A.next a q o r
    (e.1,e.2.1,e.2.2.1,Fin.elim0)⟩
def instructions (A : Mixed S Q O R k d) (t : Tree S) (s : Runner O R) (h : List R) (r : R) :=
  let x := location (mixedPlain A) t s h
  (A.next (t x.1) x.2 (s h) r).2.2.2
def amounts (A : Mixed S Q O R k d) (t : Tree S) (s : Runner O R) (n : ℕ) :
    List R → Option (Values k) :=
  List.rec (some 0) fun r h rec =>
    rec.bind fun v => execute A.upper n v (instructions A t s h r)
def mixedLevel (A : Mixed S Q O R k d) (t : Tree S) (n : ℕ) :=
  ∃ s, Accept (mixedPlain A) t s ∧ ∀ h, amounts A t s n h ≠ none
end Parity   end   section   namespace Parity
set_option maxHeartbeats 1600000
def pairTest (i : Fin 2) : Bool := decide (i.val = 0)
end Parity   end   section   namespace Parity
set_option maxHeartbeats 2000000
open Nat.Partrec.Code Encodable
abbrev NatTest := ℕ × ℕ × ℕ → Bool
end Parity   end   section   namespace Parity
set_option maxHeartbeats 1000000
def pairSigns (i : Fin 4) := decide (i.val % 2 = 0)
end Parity   end   section   namespace Parity
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 65536
open Nat.Partrec.Code Encodable Denumerable
def eventuallyFixed {S Q O R : Type} {k d : ℕ} (A : Mixed S Q O R k d) :=
  ∃ b, ∀ m ≥ b, ∀ t, mixedLevel A t m ↔ mixedLevel A t b
def uniformMixed {S Q O R : Type} {k d : ℕ} (A : Mixed S Q O R k d) :=
  ∃ n, ∀ t, mixedLevel A t n
end Parity   end   section   namespace Parity
set_option maxHeartbeats 2200000
open Nat.Partrec.Code Encodable Denumerable
def SigmaOneSet (A : ℕ → Prop) :=
  ∃ f : ℕ × ℕ → Bool, Computable f ∧ ∀ n, A n ↔ ∃ v, f (n,v) = true
def SigmaTwoSet (A : ℕ → Prop) :=
  ∃ f : NatTest, Computable f ∧ ∀ n, A n ↔ ∃ u, ∀ v, f (n,u,v) = true
def completeOne (A : ℕ → Prop) := SigmaOneSet A ∧ ∀ P, SigmaOneSet P → P ≤₀ A
def completeTwo (A : ℕ → Prop) := SigmaTwoSet A ∧ ∀ P, SigmaTwoSet P → P ≤₀ A
end Parity   end   section   namespace Parity   open Encodable
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 32768
abbrev LetterOp (k : ℕ) := Option (Fin k × Bool) ⊕ Fin k
abbrev Address := ℕ × ℕ × ℕ × ℕ
abbrev Entry (k : ℕ) := Bool × ℕ × ℕ × List (LetterOp k)
abbrev RawTable (k : ℕ) := Address × ℕ × ℕ × (Fin k → Bool) × List (Address × Entry k)
variable {k : ℕ}
def instructionOf : LetterOp k → Command k
  | .inl none => .inl .idle
  | .inl (some (i,true)) => .inl (.add i)
  | .inl (some (i,false)) => .inl (.reset i)
  | .inr i => .inr i
def letterOf : Command k → LetterOp k
  | .inl .idle => .inl none
  | .inl (.add i) => .inl (some (i,true))
  | .inl (.reset i) => .inl (some (i,false))
  | .inr i => .inr i
def parseCode {T : Type} [Primcodable T] (d : T) (n : ℕ) : T :=
  (Encodable.decode n).getD d
def readTable (k : ℕ) : ℕ → RawTable k := parseCode ((0,0,0,0),0,0,fun _ => false,[])
def lookupCode {T U : Type} [DecidableEq T] (d : U) (l : List (T × U)) (x : T) :=
  (l.lookup x).getD d
def fetch (a : RawTable k) (u : Address) : Entry k :=
  lookupCode (false,0,0,[]) a.2.2.2.2 u
def confine (d v : ℕ) : Fin (d+1) := ⟨min d v,Nat.lt_succ_of_le (Nat.min_le_left d v)⟩
abbrev Alpha (a : RawTable k) := Fin a.1.1
abbrev TabState (a : RawTable k) := Fin (a.1.2.1+1)
abbrev Offer (a : RawTable k) := Fin a.1.2.2.1
abbrev Reply (a : RawTable k) := Fin (a.1.2.2.2+1)
def interpretTable (a : RawTable k) : Mixed (Alpha a) (TabState a) (Offer a) (Reply a) k a.2.1 :=
  ⟨confine a.1.2.1 a.2.2.1,a.2.2.2.1,fun s q o r =>
    let e := fetch a (s.val,q.val,o.val,r.val)
    (e.1,confine a.1.2.1 e.2.1,confine a.2.1 e.2.2.1,e.2.2.2.map instructionOf)⟩
end Parity   end   section   namespace Parity   noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 65536
variable {I C : Type} [Primcodable C] {k : ℕ} {n : I → ℕ}
def machineAt (k n : ℕ) := interpretTable (readTable k n)
end   end Parity   end   section   namespace Parity   noncomputable section   open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 65536
variable {S Q O R S' Q' O' R' : Type} {k d e : ℕ} {A : Mixed S Q O R k d}
def increasingLevels (A : Mixed S Q O R k d) :=
  ∀ n t, mixedLevel A t n → mixedLevel A t (n+1)
def properLevels (A : Mixed S Q O R k d) :=
  ∃ t, ∀ n, ¬ mixedLevel A t n
def fullLevels (A : Mixed S Q O R k d) :=
  ∀ t, ∃ n, mixedLevel A t n
end   end Parity   end   section   namespace Parity   open scoped Classical   noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 65536
variable {k : ℕ}
abbrev Port (a : RawTable k) := Alpha a × TabState a × Offer a × Reply a
def edgeCode (a : RawTable k) (x : Port a) : Entry k :=
  let e := (interpretTable a).next x.1 x.2.1 x.2.2.1 x.2.2.2
  (e.1,e.2.1.val,e.2.2.1.val,e.2.2.2.map letterOf)
def noClear (l : List (LetterOp 2)) :=
  ∀ x ∈ l, x ≠ .inl (some (0,false)) ∧ x ≠ .inl (some (1,false))
def hits (j : Fin 2) (l : List (LetterOp 2)) :=
  l.foldl (fun m x => m + if x = .inr j then 1 else 0) 0
def within (u v : Fin 2 → Bool) (l : List (LetterOp 2)) :=
  noClear l ∧ ∀ j, (u j).toNat + hits j l ≤ (v j).toNat
def singlePair (a : RawTable 2) :=
  a.2.2.2.1 = pairTest ∧ ∃ f : TabState a → Bool × (Fin 2 → Bool),
    (f (interpretTable a).start).1 = true ∧ ∀ x : Port a,
      let e := (interpretTable a).next x.1 x.2.1 x.2.2.1 x.2.2.2
      noClear (edgeCode a x).2.2.2 ∧ ((f x.2.1).1 = true →
        (f e.2.1).1 = true ∧ within (f x.2.1).2 (f e.2.1).2 (edgeCode a x).2.2.2)
def byDirection (a : RawTable k) :=
  a.1.2.2.2 = 1 ∧ ∃ r : Reply a, ∀ x : Port a,
    (edgeCode a x).1 = decide (x.2.2.2 = r)
def spineRule (q sink : ℕ) (e : Entry 4) :=
  (q = sink → e.2.1 = sink ∧ e.2.2.1 = 0 ∧ e.2.2.2 = []) ∧
  (q ≠ sink → e.2.2.1 = 1) ∧
  (e.1 = true → e.2.1 = sink ∧ e.2.2.2 = [])
def twoPair (a : RawTable 4) :=
  a.2.2.2.1 = pairSigns ∧ byDirection a ∧ ∃ q : TabState a, ∀ x : Port a,
    spineRule x.2.1.val q.val (edgeCode a x)
end   end Parity   end   section   namespace Parity   open scoped Classical   noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 65536
def altProblem (w : ℕ → RawTable 2) (x : ℕ) :=
  singlePair (w x) ∧ eventuallyFixed (interpretTable (w x))
def ndProblem (w : ℕ → RawTable 2) (x : ℕ) :=
  singlePair (w x) ∧ byDirection (w x) ∧ uniformMixed (interpretTable (w x))
def pairProblem (w : ℕ → RawTable 4) (x : ℕ) :=
  twoPair (w x) ∧ increasingLevels (interpretTable (w x)) ∧
    eventuallyFixed (interpretTable (w x))
end   end Parity   end   section   namespace Parity
abbrev Instruction (Q : Type) (k d : ℕ) := Bool × Q × Fin (d+1) × (Fin k → Fin 3)
abbrev Leaf (Q : Type) (k d : ℕ) := Instruction Q k d ⊕ Bool
structure PositiveAut (S Q : Type) (k d : ℕ) where
  start : Q
  formula : S → Q → Turn (Leaf Q k d)
variable {S Q Z : Type} {k d n : ℕ}
abbrev SyntaxNode (Q : Type) (k n : ℕ) := AtNode (Q ⊕ Bool) k n
def expand (A : PositiveAut S Q k d) (s : S) : Q ⊕ Bool → Turn (Leaf Q k d)
  | .inl q => A.formula s q
  | .inr b => .done (.inr b)
def bring : Leaf Q k d → Instruction (Q ⊕ Bool) k (d+1)
  | .inl (a,q,p,u) => (a,.inl q,p.castSucc,u)
  | .inr b => (false,.inr b,
      if b then ⟨0,Nat.zero_lt_succ (d+1)⟩ else ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ d)⟩,
      fun _ => ⟨0,Nat.zero_lt_succ 2⟩)
def land (x : SyntaxNode Q k n) (z : Leaf Q k d) : SyntaxNode Q k n :=
  ((bring z).1 :: x.1,childState x.2.2 (bring z))
def allow (x : SyntaxNode Q k n) (T : ℕ → SyntaxNode Q k n → Prop) (z : Leaf Q k d) :=
  (∀ i, costAfter x.2.2 (bring z) i ≤ n) ∧ T (bring z).2.2.1.val (land x z)
def nativeLeaf (x : SyntaxNode Q k n) (T : ℕ → SyntaxNode Q k n → Prop) : Leaf Q k d → Prop
  | .inl e => allow x T (.inl e : Leaf Q k d)
  | .inr b => b = true
def formulaRule (A : PositiveAut S Q k d) (t : Tree S) (n : ℕ) : Rule (SyntaxNode Q k n) :=
  fun x T => forceTurn true (nativeLeaf x T) (expand A (t x.1) x.2.1)
def formulaWin (A : PositiveAut S Q k d) (t : Tree S) (n : ℕ) :=
  ∃ U, U ([],Sum.inl A.start,pack n 0) ∧ Region (formulaRule A t n) (d+2) True U
variable [Fintype S] [Fintype Q]
def formulaSize (A : PositiveAut S Q k d) :=
  Finset.univ.sup fun p : S × (Q ⊕ Bool) => span (expand A p.1 p.2)
def normalize (A : PositiveAut S Q k d) :
    TreeAut S (Q ⊕ Bool) (TurnPlan (formulaSize A)) (TurnPlan (formulaSize A)) k (d+1) :=
  ⟨.inl A.start,fun s q a b => bring (playTurn (expand A s q) a b)⟩
end Parity   end   section   namespace Parity
variable {S Q O : Type} {k d : ℕ} [Fintype S] [DecidableEq S] [Fintype Q] [DecidableEq Q]
def decidePositive (A : PositiveAut S Q k d) :=
  if Fintype.card S = 0 then some 0 else uniformWitness (normalize A)
theorem positive_decision (A : PositiveAut S Q k d) :
    (decidePositive A = none ↔ ¬ ∃ n, ∀ t, formulaWin A t n) ∧
    ∀ n, decidePositive A = some n → ∀ t, formulaWin A t n := by sorry
theorem nondeterministic_decision [Fintype O] [DecidableEq O] (A : ND S Q O k d) :
    (uniformWitness (alternate A) = none ↔ ¬ ∃ n, ∀ t, NDaccept A t n) ∧
    ∀ n, uniformWitness (alternate A) = some n → ∀ t, NDaccept A t n := by sorry
end Parity   end   section   namespace Parity   open scoped Classical   noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 65536
def cylinder (m j : ℕ) : Set (Tree (Fin m)) := {t | (t []).val = j}
def taggedInputs (m j : ℕ) (a : RawTable 2) :=
  a.1.1 = m ∧ singlePair a ∧ byDirection a ∧ increasingLevels (interpretTable a) ∧
    ∀ t, (∃ n, mixedLevel (interpretTable a) t n) ↔ (t []).val = j
end   end Parity   end   section   namespace Parity
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 65536
theorem alternating_stabilization :
    completeTwo (altProblem (readTable 2)) ∧
    ∀ L, SigmaTwoSet L → ∃ g : ℕ → ℕ, Primrec g ∧ ∀ n,
      (L n ↔ altProblem (readTable 2) (g n)) ∧ singlePair (readTable 2 (g n)) ∧
      increasingLevels (machineAt 2 (g n)) ∧ properLevels (machineAt 2 (g n)) := by sorry
theorem nondeterministic_universality :
    completeOne (ndProblem (readTable 2)) ∧
    (∀ L, SigmaOneSet L → ∃ g : ℕ → ℕ, Primrec g ∧ ∀ n,
      (L n ↔ ndProblem (readTable 2) (g n)) ∧ singlePair (readTable 2 (g n)) ∧
      byDirection (readTable 2 (g n)) ∧ increasingLevels (machineAt 2 (g n)) ∧
      fullLevels (machineAt 2 (g n))) ∧
    ∃ m j, RegularLanguage (cylinder m j) ∧ (∃ t, t ∈ cylinder m j) ∧
      (∃ t, t ∉ cylinder m j) ∧ ¬ ∃ D : ℕ → Prop, ComputablePred D ∧
        ∀ n, taggedInputs m j (readTable 2 n) → (D n ↔ eventuallyFixed (machineAt 2 n)) := by sorry
theorem nondeterministic_stabilization :
    completeTwo (pairProblem (readTable 4)) ∧
    ∀ L, SigmaTwoSet L → ∃ g : ℕ → ℕ, Primrec g ∧ ∀ n,
      (L n ↔ pairProblem (readTable 4) (g n)) ∧ twoPair (readTable 4 (g n)) ∧
      increasingLevels (machineAt 4 (g n)) ∧ properLevels (machineAt 4 (g n)) := by sorry
end Parity   end
