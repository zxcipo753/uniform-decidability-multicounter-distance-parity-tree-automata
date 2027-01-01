module
public import Parity.RenameTables
@[expose] public section
namespace Parity
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 65536
variable {k : ℕ}

abbrev Port (a : RawTable k) := Alpha a × TabState a × Offer a × Reply a
def portBook (a : RawTable k) := (Book.fin a.1.1).prod ((Book.fin (a.1.2.1+1)).prod
  ((Book.fin a.1.2.2.1).prod (Book.fin (a.1.2.2.2+1))))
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

theorem hits_prim (j : Fin 2) : Primrec (hits j) :=
  Primrec.list_foldl (h := fun (_ : List (LetterOp 2)) (p : ℕ × LetterOp 2) =>
    p.1 + if p.2 = .inr j then 1 else 0) .id (.const _)
    (Primrec.nat_add.comp (Primrec.fst.comp .snd)
      (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp .snd) (.const _)) (.const _) (.const _)))

theorem within_prim : PrimrecPred (fun x : (Fin 2 → Bool) × (Fin 2 → Bool) × List (LetterOp 2) =>
    within x.1 x.2.1 x.2.2) := by
  have clean : PrimrecPred noClear := PrimrecPred.forall_mem_list
    (((Primrec.eq.comp .id (.const _)).not).and ((Primrec.eq.comp .id (.const _)).not))
  let T := (Fin 2 → Bool) × (Fin 2 → Bool) × List (LetterOp 2)
  have bound (j : Fin 2) : PrimrecPred (fun x : T =>
      (x.1 j).toNat + hits j x.2.2 ≤ (x.2.1 j).toNat) :=
    Primrec.nat_le.comp (Primrec.nat_add.comp
      ((Primrec.dom_bool Bool.toNat).comp (Primrec.fin_app.comp .fst (.const j)))
      ((hits_prim j).comp (Primrec.snd.comp .snd)))
      ((Primrec.dom_bool Bool.toNat).comp (Primrec.fin_app.comp (Primrec.fst.comp .snd) (.const j)))
  refine ((clean.comp (Primrec.snd.comp .snd)).and ((bound 0).and (bound 1))).of_eq fun x =>
    and_congr Iff.rfl ?_
  exact ⟨fun h j => by
    rcases show j = 0 ∨ j = 1 by omega with rfl|rfl
    · exact h.1
    · exact h.2,fun h => ⟨h 0,h 1⟩⟩

variable {I C : Type} [Primcodable C] {c : I → C} {a : I → RawTable k}

theorem port_keys (h : Via c a) : Via c (fun i => (portBook (a i)).keys) :=
  (h.left.left.map Primrec.list_range).op
    (((h.left.right.left.map Primrec.succ).map Primrec.list_range).op
      ((h.left.right.right.left.map Primrec.list_range).op
        ((h.left.right.right.right.map Primrec.succ).map Primrec.list_range)
        prim_cart) prim_cart) prim_cart

theorem edge_prim (h : Via c a) (x : ∀ i, Port (a i))
    (hx : Via c (fun i => (portBook (a i)).key (x i))) :
    Via c (fun i => edgeCode (a i) (x i)) := by
  have e := h.op hx (fetch_prim k)
  refine e.left.both ((h.left.right.left.op e.right.left Primrec.nat_min).both
    ((h.right.left.op e.right.right.left Primrec.nat_min).both ?_))
  exact e.right.right.right.map (Primrec.list_map (g := fun (_ : List (LetterOp k)) x => letterOf (instructionOf x)) .id
    ((Primrec.dom_finite (fun x : LetterOp k => letterOf (instructionOf x))).comp .snd)) |>.eqv
      fun i => by simp only [interpretTable,List.map_map,Function.comp_def]; rfl

theorem direction_test (ha : Via c a) : Testable c (fun i => byDirection (a i)) := by
  refine (ha.left.right.right.right.rel (.fix 1) Primrec.eq).conj ?_
  apply Via.ex (fun i => Book.fin ((a i).1.2.2.2+1))
    ((ha.left.right.right.right.map Primrec.succ).map Primrec.list_range)
  let p := @Sigma.fst I (fun i => Reply (a i))
  let z := fun j : Σ i, Reply (a i) => (c j.1,j.2.val)
  have t := Via.base z
  apply Via.all (fun j => portBook (a (p j))) (port_keys (ha.pull p t.left))
  let u := fun j : Σ v, Port (a (p v)) => (z j.1,(portBook (a (p j.1))).key j.2)
  have s := Via.base u
  have e := edge_prim (ha.pull (fun j : Σ v, Port (a (p v)) => p j.1) s.left.left) (fun j => j.2) s.right
  exact (e.left.rel ((s.right.right.right.right.rel s.left.right Primrec.eq).dec) Primrec.eq).eqv
    fun _ => by simp only [Fin.ext_iff]; rfl

theorem single_test {a : I → RawTable 2} (ha : Via c a) :
    Testable c (fun i => singlePair (a i)) := by
  refine (ha.right.right.right.left.rel (.fix pairTest) Primrec.eq).conj ?_
  let f := fun i => (Book.fin ((a i).1.2.1+1)).arr (Book.const (Bool × (Fin 2 → Bool)))
  apply Via.ex f (((ha.left.right.left.map Primrec.succ).map Primrec.list_range).op
    (.fix (Book.const (Bool × (Fin 2 → Bool))).keys) prim_grid)
  let p := @Sigma.fst I (fun i => TabState (a i) → Bool × (Fin 2 → Bool))
  let z := fun j : Σ i, TabState (a i) → Bool × (Fin 2 → Bool) => (c j.1,(f j.1).key j.2)
  have t := Via.base z
  have init := (ha.left.right.left.op ha.right.right.left Primrec.nat_min).pull p t.left
  have active := via_lookup (fun j => Book.fin ((a (p j)).1.2.1+1))
    (fun _ => Book.const (Bool × (Fin 2 → Bool))) (fun j => j.2)
    (fun j => (interpretTable (a (p j))).start) t.right init
  refine active.left.test.conj ?_
  apply Via.all (fun j => portBook (a (p j))) (port_keys (ha.pull p t.left))
  let u := fun j : Σ v, Port (a (p v)) => (z j.1,(portBook (a (p j.1))).key j.2)
  have s := Via.base u
  let m := fun j : Σ v, Port (a (p v)) => a (p j.1)
  have e := edge_prim (ha.pull (fun j : Σ v, Port (a (p v)) => p j.1) s.left.left) (fun j => j.2) s.right
  let y := fun j => ((interpretTable (m j)).next j.2.1 j.2.2.1 j.2.2.2.1 j.2.2.2.2).2.1
  have read (x : ∀ j, TabState (m j)) (hx : Via u (fun j => (x j).val)) :=
    via_lookup (fun j => Book.fin ((m j).1.2.1+1)) (fun _ => Book.const (Bool × (Fin 2 → Bool)))
      (fun j => j.1.2) x s.left.right hx
  have v := read (fun j => j.2.2.1) s.right.right.left
  have w := read y e.right.left
  have clean : PrimrecPred noClear := PrimrecPred.forall_mem_list
    (((Primrec.eq.comp .id (.const _)).not).and ((Primrec.eq.comp .id (.const _)).not))
  obtain ⟨_,cl,ec⟩ := e.right.right.right
  have safe : Testable u (fun j => noClear (edgeCode (m j) j.2).2.2.2) :=
    ⟨_,clean.comp cl,fun j => by rw [ec]⟩
  refine safe.conj (v.left.test.imp (w.left.test.conj ?_))
  have tr := v.right.both (w.right.both e.right.right.right)
  obtain ⟨_,pr,eq⟩ := tr
  exact ⟨_,within_prim.comp pr,fun j => by rw [eq]; rfl⟩

theorem two_test {a : I → RawTable 4} (ha : Via c a) :
    Testable c (fun i => twoPair (a i)) := by
  refine (ha.right.right.right.left.rel (.fix pairSigns) Primrec.eq).conj ((direction_test ha).conj ?_)
  apply Via.ex (fun i => Book.fin ((a i).1.2.1+1))
    ((ha.left.right.left.map Primrec.succ).map Primrec.list_range)
  let p := @Sigma.fst I (fun i => TabState (a i))
  let z := fun j : Σ i, TabState (a i) => (c j.1,j.2.val)
  have t := Via.base z
  apply Via.all (fun j => portBook (a (p j))) (port_keys (ha.pull p t.left))
  let u := fun j : Σ v, Port (a (p v)) => (z j.1,(portBook (a (p j.1))).key j.2)
  have s := Via.base u
  have e := edge_prim (ha.pull (fun j : Σ v, Port (a (p v)) => p j.1) s.left.left) (fun j => j.2) s.right
  have src := s.right.right.left.rel s.left.right Primrec.eq
  have dst := e.right.left.rel s.left.right Primrec.eq
  have col := e.right.right.left
  have idle := e.right.right.right.rel (.fix []) Primrec.eq
  exact (src.imp (dst.conj ((col.rel (.fix 0) Primrec.eq).conj idle))).conj
    ((src.neg.imp (col.rel (.fix 1) Primrec.eq)).conj (e.left.test.imp (dst.conj idle)))

end
end Parity
