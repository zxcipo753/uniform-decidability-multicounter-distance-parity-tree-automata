module
public import Parity.CounterTrace

@[expose] public section
namespace Parity

-- Public positions may be entire reaction histories. The event is known
-- on reaching a child. Two children in one direction can have different events.
structure PublicFrame (S X V : Type) where
  root : X
  label : X → S
  event : X → V
  child : X → Bool → X → Prop

structure TraceMonitor (H D V : Type) (e : ℕ) where
  init : H
  update : H → D → V → H
  priority : H → D → V → Fin (e+1)

abbrev Offers (X Q I O R : Type) := X → Q → I → O × (R → I)

variable {S X V Q O R H I : Type} {k d e : ℕ}

def rightStep (A : TreeAut S Q O R k d) (F : PublicFrame S X V)
    (T : Offers X Q I O R) (x : X × Q × I) (a : Symbol k d) (y : X × Q × I) :=
  let c := T x.1 x.2.1 x.2.2
  ∃ r, let b := A.next (F.label x.1) x.2.1 c.1 r
       F.child x.1 b.1 y.1 ∧ y.2.1 = b.2.1 ∧ y.2.2 = c.2 r ∧ a = b.2.2

def monitored (B : TraceMonitor H (Symbol k d) V e)
    (x : ℕ → X × Q × I) (a : ℕ → Symbol k d) (s : ℕ → H) (F : PublicFrame S X V) :=
  s 0 = B.init ∧ ∀ i, s (i+1) = B.update (s i) (a i) (F.event (x (i+1)).1)

def passes (A : TreeAut S Q O R k d) (F : PublicFrame S X V)
    (B : TraceMonitor H (Symbol k d) V e) (T : Offers X Q I O R) (base : I) :=
  ∀ (x : ℕ → X × Q × I) (a : ℕ → Symbol k d) (s : ℕ → H),
    x 0 = (F.root,A.start,base) → (∀ i, rightStep A F T (x i) (a i) (x (i+1))) →
    monitored B x a s F → Wins (fun i => (B.priority (s i) (a i) (F.event (x (i+1)).1)).val)

def controlRule (A : TreeAut S Q O R k d) (F : PublicFrame S X V)
    (B : TraceMonitor H (Symbol k d) V e) : Rule (X × Q × H) :=
  fun x T => ∃ o, ∀ r y, let b := A.next (F.label x.1) x.2.1 o r
    F.child x.1 b.1 y → T (B.priority x.2.2 b.2.2 (F.event y)).val
      (y,b.2.1,B.update x.2.2 b.2.2 (F.event y))

variable {A : TreeAut S Q O R k d} {F : PublicFrame S X V}
  {B : TraceMonitor H (Symbol k d) V e} {T : Offers X Q I O R} {base : I}

set_option maxHeartbeats 1200000 in
theorem controller_region (h : passes A F B T base) :
    ∃ W, W (F.root,A.start,B.init) ∧ Region (controlRule A F B) (e+1) True W := by
  classical
  obtain ⟨W,reg,U,g,close,lose⟩ := positional (controlRule A F B) (e+1) True
  refine ⟨W,?_,reg⟩
  by_contra bad
  let P := X × Q × H
  let Z := {z : P // ¬ W z} × I
  let offer := fun z : Z => T z.1.val.1 z.1.val.2.1 z.2
  let edgeAt := fun (z : Z) (r : R) =>
    A.next (F.label z.1.val.1) z.1.val.2.1 (offer z).1 r
  let dest := fun (z : Z) (r : R) (y : X) =>
    (y,(edgeAt z r).2.1,B.update z.1.val.2.2 (edgeAt z r).2.2 (F.event y))
  let pr := fun (z : Z) (r : R) (y : X) =>
    B.priority z.1.val.2.2 (edgeAt z r).2.2 (F.event y)
  have response : ∀ z : Z, ∃ r y, F.child z.1.val.1 (edgeAt z r).1 y ∧
      U z.1.val (pr z r y).val (dest z r y) := by
    intro z
    have c := g _ z.1.property
    unfold dual controlRule at c
    dsimp only at c
    push Not at c
    exact c (offer z).1
  choose r y legal step using response
  let jump : Z → Z := fun z =>
    (⟨dest z (r z) (y z),close _ _ _ z.1.property (pr z (r z) (y z)).isLt (step z)⟩,
      (offer z).2 (r z))
  let z : ℕ → Z := Nat.rec (⟨_,bad⟩,base) (fun _ => jump)
  let x := fun i => ((z i).1.val.1,(z i).1.val.2.1,(z i).2)
  let s := fun i => (z i).1.val.2.2
  let a := fun i => (edgeAt (z i) (r (z i))).2.2
  have good := h x a s rfl (fun i => ⟨r (z i),legal (z i),rfl,rfl,rfl⟩) ⟨rfl,fun _ => rfl⟩
  exact (lose (fun i => (z i).1.val) (fun i => (pr (z i) (r (z i)) (y (z i))).val)
    (fun i => ⟨(z i).1.property,(pr _ _ _).isLt,step (z i)⟩)).mp good trivial

abbrev Delayed (H : Type) (k d : ℕ) := Option (H × Symbol k d)

def recover (B : TraceMonitor H (Symbol k d) V e) (v : V) : Delayed H k d → H
  | none => B.init
  | some (s,u) => B.update s u v

-- No future event enters the offer or any successor slot.
def delayedTable (A : TreeAut S Q O R k d) (F : PublicFrame S X V)
    (B : TraceMonitor H (Symbol k d) V e) (f : X × Q × H → O) :
    Offers X Q (Delayed H k d) O R :=
  fun x q i =>
    let s := recover B (F.event x) i
    let o := f (x,q,s)
    (o,fun r => some (s,(A.next (F.label x) q o r).2.2))

theorem delayed_card [Fintype H] (k d : ℕ) :
    Fintype.card (Delayed H k d) = 1 + Fintype.card H * Fintype.card (Symbol k d) := by
  rw [Fintype.card_option,Fintype.card_prod,Nat.add_comm]

set_option maxHeartbeats 1200000 in
theorem replace_offers (h : passes A F B T base) :
    ∃ f, passes A F B (delayedTable A F B f) none := by
  classical
  obtain ⟨W,root,U,ok,c,w⟩ := controller_region h
  have choices : ∀ z : X × Q × H, ∃ o, W z → ∀ r y,
      let b := A.next (F.label z.1) z.2.1 o r
      F.child z.1 b.1 y → U z (B.priority z.2.2 b.2.2 (F.event y)).val
        (y,b.2.1,B.update z.2.2 b.2.2 (F.event y)) := by
    intro z
    by_cases hz : W z
    · obtain ⟨o,m⟩ := ok _ hz
      exact ⟨o,fun _ => m⟩
    exact ⟨(T F.root A.start base).1,fun l => (hz l).elim⟩
  choose f hf using choices
  refine ⟨f,?_⟩
  rintro x a s start path ⟨init,run⟩
  let u := fun i => recover B (F.event (x i).1) (x i).2.2
  have eq : ∀ i, u i = s i := by
    intro i
    induction i with
    | zero => unfold u; rw [start,init]; rfl
    | succ i ih =>
      obtain ⟨r,_,_,route',sym⟩ := path i
      change (x (i+1)).2.2 = some (u i,_) at route'
      have link : (x (i+1)).2.2 = some (u i,a i) := by rw [sym]; exact route'
      change recover B _ _ = _
      rw [link,recover,ih,run]
  let z := fun i => ((x i).1,(x i).2.1,s i)
  let p := fun i => B.priority (s i) (a i) (F.event (x (i+1)).1)
  have next : ∀ i, W (z i) → U (z i) (p i).val (z (i+1)) := by
    intro i m
    obtain ⟨r,dir,q,_,sym⟩ := path i
    let b := A.next (F.label (x i).1) (x i).2.1 (f ((x i).1,(x i).2.1,u i)) r
    change F.child _ b.1 _ at dir
    change (x (i+1)).2.1 = b.2.1 at q
    change a i = b.2.2 at sym
    have e : b = A.next (F.label (x i).1) (x i).2.1 (f (z i)) r := by
      unfold b
      rw [eq]
    rw [e] at dir sym q
    have step := hf _ m r (x (i+1)).1 dir
    change U (z i) (B.priority (s i) (a i) _).val ((x (i+1)).1,(x (i+1)).2.1,s (i+1))
    rw [run,q,sym]
    exact step
  have mem : ∀ i, W (z i) := by
    intro i
    induction i with
    | zero => unfold z; rw [start,init]; exact root
    | succ i ih => exact c _ _ _ ih (p i).isLt (next i ih)
  exact (w z (fun i => (p i).val) (fun i => ⟨mem i,(p i).isLt,next i (mem i)⟩)).mpr trivial

theorem right_cap [Fintype X] [Fintype Q] [Fintype I]
    (qual : ∀ (x : ℕ → X × Q × I) (a : ℕ → Symbol k d), x 0 = (F.root,A.start,base) →
      (∀ i, rightStep A F T (x i) (a i) (x (i+1))) → balanced a)
    {x : ℕ → X × Q × I} {a : ℕ → Symbol k d} (init : x 0 = (F.root,A.start,base))
    (path : ∀ i, rightStep A F T (x i) (a i) (x (i+1)))
    {z : ℕ → Values k} (zero : z 0 = 0) (step : ∀ i, z (i+1) = vector (a i).2 (z i))
    (n : ℕ) (j : Fin k) :
    z n j ≤ Fintype.card X * Fintype.card Q * Fintype.card I := by
  have law : Streett (rightStep A F T) (x 0) (fun v => v.2 j = 1) (fun v => v.2 j = 2) :=
    fun y u first e => qual y u (first.trans init) e j
  have h := finite_streett_cap (z := fun i => z i j) (fun v : Symbol k d => v.2 j)
    law path (by rw [zero]; rfl) (fun i => by rw [step]; rfl) n
  simpa [Nat.mul_assoc] using h

end Parity
