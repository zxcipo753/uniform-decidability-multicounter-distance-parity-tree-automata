module
public import Parity.RightQualitative
public import Parity.CutoffSearch

@[expose] public section
namespace Parity

variable {S Q O R I : Type} {k d m : ℕ} {A : TreeAut S Q O R k d}
    {t : Tree S} {T : Offers (List Bool) Q I O R} {base : I}

-- Direction histories are the public nodes in the base game. Private
-- traces can reach the same node in different states and copies.
def baseFrame (t : Tree S) : PublicFrame S (List Bool) Unit :=
  ⟨[],t,fun _ => (),fun l b h => h = b :: l⟩

def safeTables (A : TreeAut S Q O R k d) (t : Tree S) (T : Offers (List Bool) Q I O R)
    (base : I) (m : ℕ) :=
  ∀ (x : ℕ → List Bool × Q × I) (a : ℕ → Symbol k d), x 0 = ([],A.start,base) →
    (∀ i, rightStep A (baseFrame t) T (x i) (a i) (x (i+1))) →
    Wins (fun i => (a i).1.val) ∧ ∀ i j, countTrace a i j ≤ m

def runTables (A : TreeAut S Q O R k d) (t : Tree S) (T : Offers (List Bool) Q I O R)
    (base : I) : List R → List Bool × Q × I
  | [] => ([],A.start,base)
  | r :: l =>
    let x := runTables A t T base l
    let c := T x.1 x.2.1 x.2.2
    let b := A.next (t x.1) x.2.1 c.1 r
    (b.1 :: x.1,b.2.1,c.2 r)

theorem table_strategy [Nonempty R] (safe : safeTables A t T base m) : D A t m := by
  let z := runTables A t T base
  let s : Runner O R := fun l => (T (z l).1 (z l).2.1 (z l).2.2).1
  have same : ∀ l, location A t s l = ((z l).1,(z l).2.1) := by
    intro l
    induction l with
    | nil => rfl
    | cons r l ih => rw [location,ih]; rfl
  have all : ∀ r : ℕ → R, Wins (fun i => (edge A t s (past r i) (r i)).2.2.1.val) ∧
      ∀ i j, total A t s (past r i) j ≤ m := by
    intro r
    let x := fun i => z (past r i)
    let w := fun i => (edge A t s (past r i) (r i)).2.2
    have h : ∀ i, rightStep A (baseFrame t) T (x i) (w i) (x (i+1)) := by
      intro i
      refine ⟨r i,rfl,rfl,rfl,?_⟩
      unfold w edge
      rw [same]
      rfl
    obtain ⟨even,cost⟩ := safe x w rfl h
    have eq : ∀ i, total A t s (past r i) = countTrace w i := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih => rw [past,total,ih]; rfl
    exact ⟨even,fun i j => by rw [eq]; exact cost i j⟩
  refine ⟨s,fun r => (all r).1,fun l => ?_⟩
  obtain ⟨r,i,rfl⟩ := past_rep l
  exact (all r).2 i

set_option maxHeartbeats 1200000 in
theorem fill_tables [Nonempty R] (h : D A t m) (enc : BVec k m → I)
    (dec : I → BVec k m) (inv : ∀ v, dec (enc v) = v) :
    ∃ T, safeTables A t T (enc (pack m 0)) m := by
  classical
  have ctrl : Controls A t m true := (controls_iff true).mpr ⟨fun _ => rfl,fun _ => h⟩
  obtain ⟨W,root,U,g,c,w⟩ := ctrl
  have act : ∀ x, ∃ o, W x → ∀ r,
      let e := A.next (t x.1) x.2.1 o r
      (∀ j, costAfter x.2.2 e j ≤ m) ∧ U x e.2.2.1.val (e.1 :: x.1,childState x.2.2 e) := by
    intro x
    by_cases hx : W x
    · have v := g _ hx
      unfold sideRule at v
      simp only [↓reduceIte,dual,blockRule] at v
      push Not at v
      obtain ⟨o,ho⟩ := v
      exact ⟨o,fun _ => ho⟩
    obtain ⟨s,_⟩ := h
    exact ⟨s [],fun hz => (hx hz).elim⟩
  choose o ho using act
  let T : Offers (List Bool) Q I O R := fun l q i =>
    let a := o (l,q,dec i)
    (a,fun r => enc (pack m (costAfter (dec i) (A.next (t l) q a r))))
  refine ⟨T,?_⟩
  intro x a start path
  let v := fun i => ((x i).1,(x i).2.1,dec (x i).2.2)
  have step : ∀ i, W (v i) → unpack (v i).2.2 = countTrace a i →
      U (v i) (a i).1.val (v (i+1)) ∧ unpack (v (i+1)).2.2 = countTrace a (i+1) := by
    intro i wi eq
    obtain ⟨r,child,q,next,sym⟩ := path i
    let b := A.next (t (x i).1) (x i).2.1 (o (v i)) r
    change (x (i+1)).1 = b.1 :: (x i).1 at child
    change (x (i+1)).2.1 = b.2.1 at q
    change (x (i+1)).2.2 = enc (pack m (costAfter (v i).2.2 b)) at next
    change a i = b.2.2 at sym
    have dst : v (i+1) = (b.1 :: (x i).1,childState (v i).2.2 b) := by
      unfold v
      rw [child,q,next,inv]
      rfl
    have good : ∀ j, costAfter (v i).2.2 b j ≤ m := (ho _ wi r).1
    rw [dst,countTrace,sym]
    refine ⟨(ho _ wi r).2,?_⟩
    change unpack (pack m (costAfter (v i).2.2 b)) = _
    rw [unpack_pack good,costAfter,eq]
  have all : ∀ i, W (v i) ∧ unpack (v i).2.2 = countTrace a i := by
    intro i
    induction i with
    | zero =>
      unfold v
      rw [start,inv]
      exact ⟨root,unpack_pack (fun _ => Nat.zero_le _)⟩
    | succ i ih =>
      obtain ⟨edge',g'⟩ := step i ih.1 ih.2
      exact ⟨c _ _ _ ih.1 (a i).1.isLt edge',g'⟩
  refine ⟨(w v _ (fun i => ⟨(all i).1,(a i).1.isLt,(step i (all i).1 (all i).2).1⟩)).mpr rfl,?_⟩
  intro i j
  rw [← (all i).2]
  exact Nat.le_of_lt_succ ((v i).2.2 j).isLt

theorem right_tables_iff [Nonempty R] (A : TreeAut S Q O R k d) (t : Tree S) (m : ℕ) :
    D A t m ↔ ∃ T, safeTables A t T (pack (k := k) m 0) m :=
  ⟨fun h => fill_tables h id id (fun _ => rfl),fun ⟨_,ok⟩ => table_strategy ok⟩

end Parity
