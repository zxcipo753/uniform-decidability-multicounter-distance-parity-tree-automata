module
public import Parity.RightRouting
public import Parity.Stages

@[expose] public section
namespace Parity

variable {S X V Q O R I : Type} {k d m : ℕ}
abbrev Joint (V : Type) (k d : ℕ) := Symbol k d × V

def rightTest (stable : ℕ → Prop) (m : ℕ) (depth : V → ℕ)
    (s : Finset (Joint V k d)) :=
  (∀ j, (∃ x ∈ s, x.1.2 j = 1) → ∃ x ∈ s, x.1.2 j = 2) ∧
    ((∀ j < m, ¬ stable j →
        (∃ x ∈ s, j ≤ depth x.2) → ∃ x ∈ s, j < depth x.2) →
      ∃ x ∈ s, x.1.1.val % 2 = 0 ∧ ∀ y ∈ s, y.1.1.val ≤ x.1.1.val)

variable [Fintype V] [DecidableEq V] {stable : ℕ → Prop} {depth : V → ℕ}

abbrev jointMax (V : Type) [Fintype V] (k d : ℕ) := 2 * Fintype.card (Joint V k d) + 1

noncomputable def rightMonitor (stable : ℕ → Prop) (m : ℕ) (depth : V → ℕ) (k d : ℕ) :
    TraceMonitor (Recent (Joint V k d)) (Symbol k d) V (jointMax V k d) := by
  classical
  exact ⟨fun _ => ∅,fun h u v => remember h (u,v),fun h u v =>
    ⟨recColour (rightTest stable m depth) (window h (u,v)),by
      have := Finset.card_le_univ (window h (u,v))
      unfold jointMax recColour
      split <;> omega⟩⟩

def JointOK (a : ℕ → Symbol k d) (v : ℕ → V) (stable : ℕ → Prop) (m : ℕ) (depth : V → ℕ) :=
  balanced a ∧ (StageFair (depth ∘ v) stable m → Wins (fun i => (a i).1.val))

omit [DecidableEq V] in
theorem joint_test (a : ℕ → Symbol k d) (v : ℕ → V) :
    rightTest stable m depth (recurrent (fun i => (a i,v i))) ↔ JointOK a v stable m depth := by
  let w := fun i => (a i,v i)
  unfold rightTest JointOK balanced StageFair
  constructor
  · rintro ⟨st,p⟩
    constructor
    · intro j h
      exact (often_recurrent w (fun z => z.1.2 j = 2)).mpr
        (st j ((often_recurrent w (fun z => z.1.2 j = 1)).mp h))
    intro f
    apply (recurrent_wins w (fun z => z.1.1.val)).mpr
    apply p
    intro j l b h
    exact (often_recurrent w (fun z => j < depth z.2)).mp
      (f j l b ((often_recurrent w (fun z => j ≤ depth z.2)).mpr h))
  rintro ⟨st,p⟩
  constructor
  · intro j h
    exact (often_recurrent w (fun z => z.1.2 j = 2)).mp
      (st j ((often_recurrent w (fun z => z.1.2 j = 1)).mpr h))
  intro f
  apply (recurrent_wins w (fun z => z.1.1.val)).mp
  apply p
  intro j l b h
  exact (often_recurrent w (fun z => j < depth z.2)).mpr
    (f j l b ((often_recurrent w (fun z => j ≤ depth z.2)).mp h))

variable {A : TreeAut S Q O R k d} {F : PublicFrame S X V}
  {T : Offers X Q I O R} {base : I}

def qualitative (A : TreeAut S Q O R k d) (F : PublicFrame S X V)
    (T : Offers X Q I O R) (base : I) (stable : ℕ → Prop) (m : ℕ) (depth : V → ℕ) :=
  ∀ (x : ℕ → X × Q × I) (a : ℕ → Symbol k d), x 0 = (F.root,A.start,base) →
    (∀ i, rightStep A F T (x i) (a i) (x (i+1))) →
    JointOK a (fun i => F.event (x (i+1)).1) stable m depth

theorem right_monitor_iff :
    passes A F (rightMonitor stable m depth k d) T base ↔ qualitative A F T base stable m depth := by
  classical
  let B := rightMonitor stable m depth k d
  have transfer : ∀ (x : ℕ → X × Q × I) (a : ℕ → Symbol k d) (s : ℕ → Recent (Joint V k d)),
      monitored B x a s F →
      (Wins (fun i => (B.priority (s i) (a i) (F.event (x (i+1)).1)).val) ↔
        JointOK a (fun i => F.event (x (i+1)).1) stable m depth) := by
    intro x a s run
    let v := fun i => F.event (x (i+1)).1
    have step : ∀ i, s (i+1) = remember (s i) (a i,v i) := run.2
    exact (monitor_correct (rightTest stable m depth) (w := fun i => (a i,v i)) step).trans
      (joint_test a v)
  constructor
  · intro h x a init path
    let s : ℕ → Recent (Joint V k d) :=
      Nat.rec B.init (fun i t => B.update t (a i) (F.event (x (i+1)).1))
    have g : monitored B x a s F := ⟨rfl,fun _ => rfl⟩
    exact (transfer x a s g).mp (h x a s init path g)
  intro h x a s init path run
  exact (transfer x a s run).mpr (h x a init path)

def countTrace (a : ℕ → Symbol k d) : ℕ → Values k
  | 0 => 0
  | i+1 => vector (a i).2 (countTrace a i)

def onFair (A : TreeAut S Q O R k d) (F : PublicFrame S X V) (T : Offers X Q I O R)
    (base : I) (stable : ℕ → Prop) (m : ℕ) (depth : V → ℕ) (b : ℕ) :=
  ∀ (x : ℕ → X × Q × I) (a : ℕ → Symbol k d), x 0 = (F.root,A.start,base) →
    (∀ i, rightStep A F T (x i) (a i) (x (i+1))) →
    StageFair (fun i => depth (F.event (x (i+1)).1)) stable m →
    Wins (fun i => (a i).1.val) ∧ ∀ i j, countTrace a i j ≤ b

def extendPublic (F : PublicFrame S X V) (stable : ℕ → Prop) (m : ℕ) (depth : V → ℕ) :=
  ∀ (x : ℕ → X), x 0 = F.root → (∀ i, ∃ b, F.child (x i) b (x (i+1))) → ∀ n,
    ∃ y : ℕ → X, (∀ i ≤ n, y i = x i) ∧ (∀ i, ∃ b, F.child (y i) b (y (i+1))) ∧
      StageFair (fun i => depth (F.event (y (i+1)))) stable m

def Padded (A : TreeAut S Q O R k d) :=
  ∀ l q o b, ∃ r, (A.next l q o r).1 = b

omit [Fintype V] [DecidableEq V] in
theorem prefix_cap {b : ℕ} (pad : Padded A) (ext : extendPublic F stable m depth)
    (safe : onFair A F T base stable m depth b)
    (x : ℕ → X × Q × I) (a : ℕ → Symbol k d) (init : x 0 = (F.root,A.start,base))
    (path : ∀ i, rightStep A F T (x i) (a i) (x (i+1))) (n : ℕ) (j : Fin k) :
    countTrace a n j ≤ b := by
  classical
  have move : ∀ i, ∃ dir, F.child (x i).1 dir (x (i+1)).1 := by
    intro i
    obtain ⟨r,g,_⟩ := path i
    exact ⟨_,g⟩
  obtain ⟨y,agree,child,fair⟩ := ext (fun i => (x i).1) (congrArg Prod.fst init) move n
  have can : ∀ i (z : Q × I), ∃ u v, rightStep A F T (y i,z) u (y (i+1),v) ∧
      (i < n → z = (x i).2 → u = a i ∧ v = (x (i+1)).2) := by
    intro i z
    by_cases e : i < n ∧ z = (x i).2
    · refine ⟨a i,(x (i+1)).2,?_,fun _ _ => ⟨rfl,rfl⟩⟩
      rw [agree i e.1.le,agree (i+1) e.1,e.2]
      exact path i
    obtain ⟨dir,g⟩ := child i
    let c := T (y i) z.1 z.2
    obtain ⟨r,h⟩ := pad (F.label (y i)) z.1 c.1 dir
    let out := A.next (F.label (y i)) z.1 c.1 r
    exact ⟨out.2.2,(out.2.1,c.2 r),⟨r,h.symm ▸ g,rfl,rfl,rfl⟩,
      fun l eq => (e ⟨l,eq⟩).elim⟩
  choose u v ok same using can
  let z : ℕ → Q × I := Nat.rec (x 0).2 v
  let w := fun i => u i (z i)
  have inv : ∀ i ≤ n, z i = (x i).2 ∧ countTrace w i = countTrace a i := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨rfl,rfl⟩
    | succ i ih =>
      intro l
      obtain ⟨k',eq⟩ := ih (by omega)
      obtain ⟨one,two⟩ := same i (z i) l k'
      refine ⟨two,?_⟩
      rw [countTrace,countTrace,eq,show w i = a i from one]
  have first : (y 0,z 0) = (F.root,A.start,base) := by
    rw [agree 0 (Nat.zero_le _),(inv 0 (Nat.zero_le _)).1]
    exact init
  rw [← (inv n le_rfl).2]
  exact (safe (fun i => (y i,z i)) w first (fun i => ok i (z i)) fair).2 n j

theorem cap_to_qualitative {b : ℕ} (pad : Padded A) (ext : extendPublic F stable m depth)
    (safe : onFair A F T base stable m depth b) :
    ∃ T' : Offers X Q (Delayed (Recent (Joint V k d)) k d) O R,
      qualitative A F T' none stable m depth := by
  have h : qualitative A F T base stable m depth := by
    intro x a init path
    refine ⟨fun j => bounded_streett (z := fun i => countTrace a i j) (fun _ => rfl)
      (fun i => prefix_cap pad ext safe x a init path i j),fun fair => (safe x a init path fair).1⟩
  obtain ⟨_,p⟩ := replace_offers (right_monitor_iff.mpr h)
  exact ⟨_,right_monitor_iff.mp p⟩

omit [Fintype V] [DecidableEq V] in
theorem qualitative_to_cap [Fintype X] [Fintype Q] [Fintype I]
    (ok : qualitative A F T base stable m depth) :
    onFair A F T base stable m depth (Fintype.card X * Fintype.card Q * Fintype.card I) := by
  intro x a init path fair
  exact ⟨(ok x a init path).2 fair,
    right_cap (fun y u f p => (ok y u f p).1) init path
      (z := countTrace a) rfl (fun _ => rfl)⟩

end Parity
