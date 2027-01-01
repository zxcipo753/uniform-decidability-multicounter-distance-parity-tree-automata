module
public import Parity.PrimitiveSize
@[expose] public section
namespace Parity
noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 65536

variable {I C B : Type} [Primcodable C] [Primcodable B] {c : I → C}
  {s o r d : I → ℕ} {Q : I → Type} [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]
  {b : ∀ i, Book (Q i) B}

abbrev Plain (s : ℕ) (Q : Type) (o r d : ℕ) := TreeAut (Fin s) Q (Fin o) (Fin (r+1)) 0 d

def simpleOut {X : Type} {d : ℕ} (a : Book X B)
    (x : Bool × X × Fin (d+1) × (Fin 0 → Fin 3)) := (x.1,a.key x.2.1,x.2.2.1.val)

structure Effective (c : I → C) (b : ∀ i, Book (Q i) B)
    (A : ∀ i, Plain (s i) (Q i) (o i) (r i) (d i)) : Prop where
  letters : Via c s
  offers : Via c o
  replies : Via c r
  degree : Via c d
  count : Via c (fun i => Fintype.card (Q i))
  states : Via c (fun i => (b i).keys)
  init : Via c (fun i => (b i).key (A i).start)
  step : ∀ {J D : Type} [Primcodable D] {z : J → D} (u : J → I),
    Via z (fun j => c (u j)) → ∀ (a : ∀ j, Fin (s (u j))) (x : ∀ j, Q (u j))
      (l : ∀ j, Fin (o (u j))) (w : ∀ j, Fin (r (u j)+1)),
    Via z (fun j => (a j).val) → Via z (fun j => (b (u j)).key (x j)) →
    Via z (fun j => (l j).val) → Via z (fun j => (w j).val) →
    Via z (fun j => simpleOut (b (u j)) ((A (u j)).next (a j) (x j) (l j) (w j)))

def vertices {X : Type} (b : Book X B) (m : ℕ) :
    Book (Fin m × Control X 0 0) (ℕ × B × BVec 0 0) :=
  (Book.fin m).prod (b.prod (Book.const _))

def diagrams (s m : ℕ) :=
  (Book.fin m).prod (((Book.fin m).arr (Book.fin s)).prod
    ((Book.fin m).arr ((Book.const Bool).arr (Book.fin m))))

theorem diagram_keys {m : I → ℕ} (hs : Via c s) (hm : Via c m) :
    Via c (fun i => (diagrams (s i) (m i)).keys) := by
  have x := hm.map Primrec.list_range
  exact x.op ((x.op (hs.map Primrec.list_range) prim_grid).op
    (x.op ((Via.fix (Book.const Bool).keys).op x prim_grid) prim_grid) prim_cart) prim_cart

def witnesses {X : Type} [Fintype X] (b : Book X B) (m d : ℕ) :=
  let v := vertices b m
  (v.arr (Book.const Bool)).prod
    (v.arr ((Book.fin (d+1)).arr (Book.fin (Fintype.card (Fin m × Control X 0 0)+1))))

variable {A : ∀ i, Plain (s i) (Q i) (o i) (r i) (d i)} {m : I → ℕ}

omit [∀ i, DecidableEq (Q i)] in
theorem vertex_keys (h : Effective c b A) (hm : Via c m) :
    Via c (fun i => (vertices (b i) (m i)).keys) :=
  (hm.map Primrec.list_range).op
    (h.states.op (.fix (Book.const (BVec 0 0)).keys) prim_cart) prim_cart

omit [∀ i, DecidableEq (Q i)] in
theorem witness_keys (h : Effective c b A) (hm : Via c m) :
    Via c (fun i => (witnesses (b i) (m i) (d i)).keys) := by
  have x := vertex_keys h hm
  have size : Via c (fun i => Fintype.card (Fin (m i) × Control (Q i) 0 0)+1) := by
    simp only [Control,Fintype.card_prod,Fintype.card_fin]
    exact (hm.op (h.count.op (.fix _) Primrec.nat_mul) Primrec.nat_mul).map Primrec.succ
  exact (x.op (.fix (Book.const Bool).keys) prim_grid).op
    (x.op (((h.degree.map Primrec.succ).map Primrec.list_range).op
      (size.map Primrec.list_range) prim_grid) prim_grid) prim_cart

theorem via_lookup {D : Type} [Primcodable D] [Nonempty D] [DecidableEq B]
    {X Y : I → Type} (a : ∀ i, Book (X i) B) (t : ∀ i, Book (Y i) D)
    (u : ∀ i, X i → Y i) (x : ∀ i, X i)
    (f : Via c (fun i => ((a i).arr (t i)).key (u i)))
    (v : Via c (fun i => (a i).key (x i))) :
    Via c (fun i => (t i).key (u i (x i))) :=
  Via.applyTable (a := a) (b := t) (u := u) (x := x) f v

theorem via_progress {l p : I → ℕ} {u v : ∀ i, Fin (d i+1) → Fin (l i)}
    (hd : Via c d) (hp : Via c p)
    (hu : Via c (fun i => ((Book.fin (d i+1)).arr (Book.fin (l i))).key (u i)))
    (hv : Via c (fun i => ((Book.fin (d i+1)).arr (Book.fin (l i))).key (v i))) :
    Testable c (fun i => Progress (p i) (u i) (v i)) := by
  unfold Progress
  apply Via.all (fun i => Book.fin (d i+1)) ((hd.map Primrec.succ).map Primrec.list_range)
  let r := @Sigma.fst I (fun i => Fin (d i+1))
  let z := fun j : Σ i, Fin (d i+1) => (c j.1,j.2.val)
  have h := Via.base z
  have k := h.right
  have f := hp.pull r h.left
  have read (w : ∀ i, Fin (d i+1) → Fin (l i))
      (a : Via c (fun i => ((Book.fin (d i+1)).arr (Book.fin (l i))).key (w i))) :=
    via_lookup (fun j => Book.fin (d (r j)+1)) (fun j => Book.fin (l (r j)))
      (fun j => w (r j)) (fun j => j.2) (a.pull r h.left) k
  have x := read u hu
  have y := read v hv
  exact ((k.op (.fix 2) Primrec.nat_mod).rel (.fix 0) Primrec.eq).imp
    ((f.rel k Primrec.nat_le).imp ((y.rel x Primrec.nat_le).conj
      ((f.rel k Primrec.eq).imp (y.rel x Primrec.nat_lt))))


omit [∀ i, DecidableEq (Q i)] in
theorem Effective.reindex {J D : Type} [Primcodable D] {z : J → D}
    (h : Effective c b A) (u : J → I) (p : Via z (fun j => c (u j))) :
    Effective z (fun j => b (u j)) (fun j => A (u j)) :=
  ⟨h.letters.pull u p,h.offers.pull u p,h.replies.pull u p,h.degree.pull u p,
    h.count.pull u p,h.states.pull u p,h.init.pull u p,
    fun v hv => h.step (u ∘ v) (p.pull v hv)⟩

variable [DecidableEq B]

omit [∀ i, DecidableEq (Q i)] in
theorem effective_check (h : Effective c b A) (hm : Via c m)
    (G : ∀ i, GraphData (Fin (s i)) (m i)) (hg : Via c (fun i => (diagrams (s i) (m i)).key (G i)))
    (W : ∀ i, Certificate (Fin (m i)) (Q i) 0 0 (d i))
    (hw : Via c (fun i => (witnesses (b i) (m i) (d i)).key (W i))) :
    Testable c (fun i => Denied (A i) (generator (G i)) 0 (W i)) := by
  let V := fun i => Fin (m i) × Control (Q i) 0 0
  let K := fun i => vertices (b i) (m i)
  let L := fun i => (Book.fin (d i+1)).arr (Book.fin (Fintype.card (V i)+1))
  have mem := via_lookup K (fun _ => Book.const Bool) (fun i => (W i).1)
    (fun i => ((G i).1,initial (A i) 0)) hw.left
    (hg.left.both (h.init.both (.fix (pack (k := 0) 0 0))))
  refine mem.test.conj ?_
  unfold vertexBlock
  dsimp only
  apply Via.all K (vertex_keys h hm)
  let r₁ := @Sigma.fst I V
  let z₁ := fun j : Σ i, V i => (c j.1,(K j.1).key j.2)
  have a := Via.base z₁
  have here := via_lookup (fun j => K (r₁ j)) (fun _ => Book.const Bool)
    (fun j => (W (r₁ j)).1) (fun j => j.2) (hw.left.pull r₁ a.left) a.right
  refine here.test.imp ?_
  apply Via.all (fun j => Book.fin (o (r₁ j))) ((h.offers.pull r₁ a.left).map Primrec.list_range)
  let r₂ := @Sigma.fst _ (fun j => Fin (o (r₁ j)))
  let z₂ := fun j : Σ v, Fin (o (r₁ v)) => (z₁ j.1,j.2.val)
  have a₂ := Via.base z₂
  apply Via.ex (fun j => Book.fin (r (r₁ (r₂ j))+1))
    (((h.replies.pull (r₁ ∘ r₂) a₂.left.left).map Primrec.succ).map Primrec.list_range)
  let r₃ := @Sigma.fst _ (fun j => Fin (r (r₁ (r₂ j))+1))
  let u := r₁ ∘ r₂ ∘ r₃
  let z₃ := fun j : Σ v, Fin (r (r₁ (r₂ v))+1) => (z₂ j.1,j.2.val)
  have a₃ := Via.base z₃
  have orig := a₃.left.left.left
  have vx := a₃.left.left.right
  let x := fun j => (r₂ (r₃ j)).2
  have label := via_lookup (fun j => Book.fin (m (u j))) (fun j => Book.fin (s (u j)))
    (fun j => (G (u j)).2.1) (fun j => (x j).1) (hg.right.left.pull u orig) vx.left
  let edgeAt := fun j => (A (u j)).next ((G (u j)).2.1 (x j).1) (x j).2.1 (r₃ j).2 j.2
  have run := h.step u orig (fun j => (G (u j)).2.1 (x j).1) (fun j => (x j).2.1)
    (fun j => (r₃ j).2) (fun j => j.2) label vx.right.left a₃.left.right a₃.right
  have move := via_lookup (fun j => Book.fin (m (u j)))
    (fun j => (Book.const Bool).arr (Book.fin (m (u j))))
    (fun j => (G (u j)).2.2) (fun j => (x j).1) (hg.right.right.pull u orig) vx.left
  have child := via_lookup (fun _ => Book.const Bool) (fun j => Book.fin (m (u j)))
    (fun j => (G (u j)).2.2 (x j).1) (fun j => (edgeAt j).1) move run.left
  let y := fun j => ((G (u j)).2.2 (x j).1 (edgeAt j).1,childState (x j).2.2 (edgeAt j))
  have empty : Via z₃ (fun j => (y j).2.2) :=
    (Via.fix (pack (k := 0) 0 0)).eqv fun _ => funext fun l => Fin.elim0 l
  have vy := child.both (run.right.left.both empty)
  have there := via_lookup (fun j => K (u j)) (fun _ => Book.const Bool)
    (fun j => (W (u j)).1) y (hw.left.pull u orig) vy
  have rx := via_lookup (fun j => K (u j)) (fun j => L (u j))
    (fun j => (W (u j)).2) x (hw.right.pull u orig) vx
  have ry := via_lookup (fun j => K (u j)) (fun j => L (u j))
    (fun j => (W (u j)).2) y (hw.right.pull u orig) vy
  have progress := via_progress (d := d ∘ u) (l := fun j => Fintype.card (V (u j))+1)
    (u := fun j => (W (u j)).2 (x j)) (v := fun j => (W (u j)).2 (y j))
    (h.degree.pull u orig) run.right.right rx ry
  exact (there.test.conj progress).eqv fun _ =>
    ⟨fun h _ => h,fun h => h (fun i => Fin.elim0 i)⟩

omit [∀ i, DecidableEq (Q i)] in
theorem effective_graph (h : Effective c b A) (hm : Via c m)
    (G : ∀ i, GraphData (Fin (s i)) (m i)) (hg : Via c (fun i => (diagrams (s i) (m i)).key (G i))) :
    Testable c (fun i => D (A i) (unfoldTree (generator (G i))) 0) := by
  suffices Testable c (fun i => ∃ W, Denied (A i) (generator (G i)) 0 W) from
    this.neg.eqv fun i => by rw [denial_iff,not_not]
  apply Via.ex (fun i => witnesses (b i) (m i) (d i)) (witness_keys h hm)
  let r₁ := @Sigma.fst I (fun i => Certificate (Fin (m i)) (Q i) 0 0 (d i))
  let z := fun j : Σ i, Certificate (Fin (m i)) (Q i) 0 0 (d i) =>
    (c j.1,(witnesses (b j.1) (m j.1) (d j.1)).key j.2)
  have v := Via.base z
  exact effective_check (h.reindex r₁ v.left) (hm.pull r₁ v.left)
    (fun j => G (r₁ j)) (hg.pull r₁ v.left) (fun j => j.2) v.right


theorem effective_inclusion {Z : I → Type} [∀ i, Fintype (Z i)] [∀ i, DecidableEq (Z i)]
    {D : Type} [Primcodable D] [DecidableEq D] {f : ∀ i, Book (Z i) D}
    {u v e : I → ℕ} {N : ∀ i, Plain (s i) (Z i) (u i) (v i) (e i)}
    (h : Effective c b A) (k : Effective c f N) :
    Testable c (fun i => ∀ t, Parity.D (N i) t 0 → Parity.D (A i) t 0) := by
  let n := fun i => cmpSize (Fintype.card (Q i)) (Fintype.card (Z i)) (d i) (e i)
  have size : Via c n := (h.count.both (k.count.both (h.degree.both k.degree))).map cmp_prim
  refine Testable.eqv (p := fun i => ∀ G : GraphData (Fin (s i)) (n i),
    Parity.D (N i) (unfoldTree (generator G)) 0 →
    Parity.D (A i) (unfoldTree (generator G)) 0) ?_ (fun i => (small_inclusion _ _).symm)
  apply Via.all (fun i => diagrams (s i) (n i)) (diagram_keys h.letters size)
  let r₁ := @Sigma.fst I (fun i => GraphData (Fin (s i)) (n i))
  let z := fun j : Σ i, GraphData (Fin (s i)) (n i) =>
    (c j.1,(diagrams (s j.1) (n j.1)).key j.2)
  have a := Via.base z
  exact (effective_graph (k.reindex r₁ a.left) (size.pull r₁ a.left)
    (fun j => j.2) a.right).imp (effective_graph (h.reindex r₁ a.left)
      (size.pull r₁ a.left) (fun j => j.2) a.right)

end
end Parity
