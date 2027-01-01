module
public import Parity.OuterSegments

@[expose] public section
namespace Parity
open scoped Classical

variable {X A R : Type} {E : Arena X A R} {n N K e : ℕ}

-- A local contract. Start and exit obligations concern ordinary positions.
-- The quantifier on the numerical vector follows the choice of both cells.
structure Terms (X : Type) where
  start : X → Prop
  give : Requirement X
  keep : Requirement X

abbrev Walk (X : Type) := X → ℕ → Counts → ℕ → X → ℕ → Counts → Prop

def Reject (L : Walk X) :=
  ∀ (x : ℕ → X) (i : ℕ → ℕ) (q : ℕ → Counts) (p : ℕ → ℕ),
    (∀ j, L (x j) (i j) (q j) (p j) (x (j+1)) (i (j+1)) (q (j+1))) → ¬ Wins p

structure Patch (E : Arena X A R) (n K : ℕ) (C : Terms X) where
  valid : X → ℕ → Counts → Prop
  link : Walk X
  size : ∀ x i q, valid x i q → i < K
  freshAt : ∀ x, C.start x → ∃ i, ∀ q, valid x i q
  play : ∀ x i u t, E.offer x u → ∃ r j, ∀ q, valid x i q → Can n q t (E.cmd u) →
    E.ok x u r ∧ ∀ y, E.dest x u r = some y →
      let m := resetMark E x u r
      let v := go q t (E.cmd u)
      C.give y m ∧ (C.keep y m → valid y j v ∧ link x i q (E.priority x u r) y j v)
  loss : Reject link

def segTerms (e : ℕ) (S : X → Prop) (U : Requirement X) : Terms X :=
  ⟨S,U,fun _ m => m ≠ some e⟩

-- Enlarge the invariant upwards. The table is unchanged and any infinite
-- real path can be traced from a single smaller vector, step by step.
theorem upward {I : Type} {T : Table X A R I} {V : State X I → Prop} (h : Defense E n T V) :
    Defense E n T (fun c => ∃ q, q ≤ c.counts ∧ V ⟨c.point,c.slot,q⟩) := by
  constructor
  · rintro c u t ⟨q,le,v⟩ ⟨o,l⟩
    obtain ⟨ok,lo⟩ := move_mono le l
    have z := h.reply _ u t v ⟨o,ok⟩
    exact ⟨z.1,fun y d => ⟨_,lo,z.2 y d⟩⟩
  intro x p m path
  choose u t y l dst eq pr mk using fun j => (path j).2
  obtain ⟨q₀,le,v⟩ := (path 0).1
  let q := fun j => Nat.rec (motive := fun _ => Counts) q₀
    (fun a w => go w (t a) (E.cmd (u a))) j
  let f := fun j => (⟨(x j).point,(x j).slot,q j⟩ : State X I)
  have good : ∀ j, q j ≤ (x j).counts ∧ V (f j) := by
    intro j
    induction j with
    | zero => exact ⟨le,v⟩
    | succ j ih =>
      have r := move_mono ih.1 (l j).2
      unfold f
      rw [eq j]
      exact ⟨r.2,(h.reply _ _ _ ih.2 ⟨(l j).1,r.1⟩).2 _ (dst j)⟩
  apply h.infinite f p m
  intro j
  refine ⟨(good j).2,u j,t j,y j,⟨(l j).1,(move_mono (good j).1 (l j).2).1⟩,
    dst j,?_,pr j,mk j⟩
  unfold f
  rw [eq j]
  rfl

theorem patch_segment [Nonempty R] {S : X → Prop} {U : Requirement X}
    (h : SegmentGraph E n K e S U) : Nonempty (Patch E n K (segTerms e S U)) := by
  obtain ⟨T,V,g,init⟩ := h
  let D := stop E e U
  let F := fun (x : X) (i : ℕ) (q : Counts) =>
    ∃ k : i < K, ∃ a, a ≤ q ∧ V ⟨x,⟨i,k⟩,a⟩
  let L : Walk X := fun x i q p y j v =>
    ∃ (a : i < K) (b : j < K) (m : Option ℕ), Edge D n T
      (fun c => ∃ w, w ≤ c.counts ∧ V ⟨c.point,c.slot,w⟩)
      ⟨x,⟨i,a⟩,q⟩ ⟨y,⟨j,b⟩,v⟩ p m
  have d := upward g
  refine ⟨⟨F,L,fun _ _ _ v => v.choose,?_,?_,?_⟩⟩
  · intro x s
    obtain ⟨i,z⟩ := init x s
    exact ⟨i.val,fun q => ⟨i.isLt,fresh 0,⟨Nat.zero_le _,fun _ => Nat.zero_le _⟩,z⟩⟩
  · intro x i u t o
    by_cases k : i < K
    · let a := T x ⟨i,k⟩ u t
      refine ⟨a.1,a.2.val,?_⟩
      rintro q ⟨_,v⟩ l
      let c : State X (Fin K) := ⟨x,⟨i,k⟩,q⟩
      have z := d.reply c u t v ⟨o,l⟩
      refine ⟨z.1.1,fun y dst => ⟨z.1.2 y dst,fun keep => ?_⟩⟩
      change resetMark E x u a.1 ≠ some e at keep
      have stay : D.dest x u a.1 = some y := by simp [D,stop,keep,dst]
      exact ⟨⟨a.2.isLt,z.2 y stay⟩,k,a.2.isLt,_,v,u,t,y,⟨o,l⟩,stay,rfl,rfl,rfl⟩
    · exact ⟨Classical.ofNonempty,0,fun _ v => (k v.choose).elim⟩
  · intro x i q p path
    choose a b m edge using path
    exact d.infinite (fun j => ⟨x j,⟨i j,a j⟩,q j⟩) p m edge

def fullTerms (S : X → Prop) : Terms X := ⟨S,fun _ _ => True,fun _ _ => True⟩

theorem patch_follow [Nonempty R] {C : Terms X} (P : Patch E n K C)
    (pos : 0 < K) (entry : ∀ x, Defender E N x (fresh 0) → C.start x)
    (always : ∀ y m, C.keep y m) : Follow E N n K := by
  have cell : ∀ x (i : Fin K) u t, ∃ r j, E.offer x u → ∀ q, P.valid x i.val q →
      Can n q t (E.cmd u) → E.ok x u r ∧ ∀ y, E.dest x u r = some y →
        let v := go q t (E.cmd u)
        P.valid y j v ∧ P.link x i.val q (E.priority x u r) y j v := by
    intro x i u t
    by_cases o : E.offer x u
    · obtain ⟨r,j,h⟩ := P.play x i.val u t o
      exact ⟨r,j,fun _ q v l => ⟨(h q v l).1,fun y d =>
        ((h q v l).2 y d).2 (always _ _)⟩⟩
    · exact ⟨Classical.ofNonempty,0,fun h => (o h).elim⟩
  choose r j h using cell
  let T : Table X A R (Fin K) := fun x i u t =>
    (r x i u t,⟨j x i u t % K,Nat.mod_lt _ pos⟩)
  let V := fun c : State X (Fin K) => P.valid c.point c.slot.val c.counts
  have step : ∀ c u t, V c → enabled E n c u t → E.ok c.point u (ans T c u t).1 ∧
      ∀ y, E.dest c.point u (ans T c u t).1 = some y →
        let z := nextState E T c u t y
        V z ∧ P.link c.point c.slot.val c.counts (E.priority c.point u (ans T c u t).1)
          y z.slot.val z.counts := by
    intro c u t v l
    have z := h c.point c.slot u t l.1 c.counts v l.2
    refine ⟨z.1,fun y dst => ?_⟩
    have g := z.2 y dst
    simp only [V,nextState,ans,T,Nat.mod_eq_of_lt (P.size _ _ _ g.1)]
    exact g
  refine ⟨T,V,⟨fun c u t v l => ⟨(step c u t v l).1,fun y d => ((step c u t v l).2 y d).1⟩,?_⟩,?_⟩
  · intro z p m path
    apply P.loss (fun i => (z i).point) (fun i => (z i).slot.val) (fun i => (z i).counts) p
    intro i
    obtain ⟨v,u,t,y,l,d,eq,pr,_⟩ := path i
    rw [eq,pr]
    exact ((step _ _ _ v l).2 _ d).2
  · intro x w
    obtain ⟨i,v⟩ := P.freshAt x (entry x w)
    exact ⟨⟨i,P.size _ _ _ (v (fresh 0))⟩,v _⟩

end Parity
