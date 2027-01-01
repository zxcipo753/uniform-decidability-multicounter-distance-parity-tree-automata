module
public import Parity.Folding
public import Parity.Collapse

@[expose] public section
namespace Parity

variable {S Q O R I : Type} {k d b : ℕ} {A : TreeAut S Q O R k d} {t : Tree S}

theorem diagram_region {C : Diagram S Q k d b} (h : Correct A C) :
    ∃ U, U ([],initial A b) ∧ Region (blockRule A (unfoldTree (graphOf C)) b) (d+1) False U := by
  let G := graphOf C
  let U := fun x : AtNode Q k b => present C (memory G x.1) x.2 = true
  let r := fun x : AtNode Q k b => labels C (memory G x.1) x.2
  let T : Policy (AtNode Q k b) := fun x p y => U y ∧ Progress p (r x) (r y)
  refine ⟨U,h.1,T,fun x u => h.2 (memory G x.1) x.2 u,
    fun _ _ _ _ _ e => e.1,?_⟩
  intro x p path
  exact iff_false_intro (progress_loses (r ∘ x) (fun j => (path j).2.1)
    (fun j => (path j).2.2.2))

-- Store the actual capped vector in the table slot. This construction
-- works at a single cap. Its slot count generally depends on that cap.
set_option maxHeartbeats 1200000 in
theorem region_builder [Nonempty R] {U : AtNode Q k b → Prop}
    (root : U ([],initial A b)) (region : Region (blockRule A t b) (d+1) False U)
    (enc : BVec k b → I) (dec : I → BVec k b) (inv : ∀ v, dec (enc v) = v) :
    ∃ B, inputTree B = t ∧ Refutes A (enc (pack b 0)) b B := by
  classical
  obtain ⟨T,h,c,w⟩ := region
  have replies : ∀ x o, ∃ a, U x →
      let e := A.next (t x.1) x.2.1 o a
      (∀ i, costAfter x.2.2 e i ≤ b) → T x e.2.2.1.val (e.1 :: x.1,childState x.2.2 e) := by
    intro x o
    by_cases dx : U x
    · obtain ⟨a,h'⟩ := h _ dx o
      exact ⟨a,fun _ => h'⟩
    · exact ⟨Classical.ofNonempty,fun f => (dx f).elim⟩
  choose rep hr using replies
  let B : Builder S Q O R I := fun l => (t l,fun q i o =>
    let a := rep (l,q,dec i) o
    (a,enc (pack b (costAfter (dec i) (A.next (t l) q o a)))))
  refine ⟨B,rfl,?_⟩
  rintro δ ⟨q,i,o,v,start,entry,zero,steps,even⟩
  let x : ℕ → AtNode Q k b := fun j => (past δ j,q j,dec (i j))
  let e := fun j => A.next (t (past δ j)) (q j) (o j) (rep (x j) (o j))
  have bd : ∀ j a, v j a ≤ b := fun j => (steps j).2.2.2.2
  have acts : ∀ j, δ j = (e j).1 ∧ q (j+1) = (e j).2.1 ∧
      i (j+1) = enc (pack b (costAfter (dec (i j)) (e j))) ∧
      v (j+1) = vector (e j).2.2.2 (v j) := by
    intro j
    exact ⟨(steps j).1,(steps j).2.1,(steps j).2.2.1,(steps j).2.2.2.1⟩
  have values : ∀ j, dec (i j) = pack b (v j) := by
    intro j
    induction j with
    | zero => rw [entry,zero,inv]
    | succ j ih => rw [(acts j).2.2.1,inv,costAfter,ih,unpack_pack (bd j),(acts j).2.2.2]
  have step : ∀ j, U (x j) → T (x j) (e j).2.2.1.val (x (j+1)) := by
    intro j u
    have safe : ∀ a, costAfter (dec (i j)) (e j) a ≤ b := by
      rw [costAfter,values j,unpack_pack (bd j),← (acts j).2.2.2]
      exact bd _
    have eq : x (j+1) = ((e j).1 :: (x j).1,childState (x j).2.2 (e j)) := by
      simp only [x,past,(acts j).1,(acts j).2.1,(acts j).2.2.1,inv,childState]
    rw [eq]
    exact hr (x j) (o j) u safe
  have all : ∀ j, U (x j) := by
    intro j
    induction j with
    | zero => simpa only [x,past,start,entry,inv,initial] using! root
    | succ j ih => exact c _ _ _ ih (e j).2.2.1.isLt (step j ih)
  exact (w x (fun j => (e j).2.2.1.val)
    (fun j => ⟨all j,(e j).2.2.1.isLt,step j (all j)⟩)).mp even

theorem capped_compression [Nonempty R] (A : TreeAut S Q O R k d) (b : ℕ) :
    Compression A (pack (k := k) b 0) b b := by
  intro t fail
  obtain ⟨_,root,r⟩ := fixed_defender fail
  exact region_builder root r id id (fun _ => rfl)

theorem zero_compression [Nonempty R] (A : TreeAut S Q O R 0 d) (i : I) (b : ℕ) :
    Compression A i b b := by
  intro t fail
  obtain ⟨_,root,r⟩ := fixed_defender fail
  exact region_builder root r (fun _ => i) (fun _ => pack b 0)
    (fun _ => funext fun a => Fin.elim0 a)

theorem diagram_sound [Nonempty R] {C : Diagram S Q k d b} (h : Correct A C) :
    ¬ D A (unfoldTree (graphOf C)) b := by
  obtain ⟨_,root,r⟩ := diagram_region h
  obtain ⟨B,tree,loss⟩ := region_builder root r id id (fun _ => rfl)
  intro win
  rw [← tree] at win
  obtain ⟨δ,path⟩ := trace_runner win (pack b 0)
  exact loss δ path

theorem diagram_iff [Fintype Q] [Nonempty R] (A : TreeAut S Q O R k d) (b : ℕ) :
    (∃ C : Diagram S Q k d b, Correct A C) ↔ ¬ Universal A b := by
  classical
  constructor
  · rintro ⟨C,h⟩ all
    exact diagram_sound h (all _)
  · intro fail
    unfold Universal at fail
    push Not at fail
    obtain ⟨_,loss⟩ := fail
    obtain ⟨_,C,ok⟩ := fold_tree loss
    exact ⟨_,ok⟩

variable [Fintype Q] [DecidableEq Q] [Fintype O] [Fintype R]
  [Fintype S] [Encodable S] [Encodable Q]

set_option synthInstance.maxSize 2000

def hasGraph (A : TreeAut S Q O R k d) (b m : ℕ) :=
  ∃ C : Compact S Q k d b m, Correct A (expandGraph C)

instance graphTest (A : TreeAut S Q O R k d) (b : ℕ) : DecidablePred (hasGraph A b) := by
  intro m
  let _ : DecidablePred (fun z : Compact S Q k d b m => Correct A (expandGraph z)) :=
    fun z => checkDiagram A (expandGraph z)
  unfold hasGraph
  infer_instance

omit [DecidableEq Q] [Fintype O] [Fintype R] [Fintype S]
  [Encodable S] [Encodable Q] in
theorem graph_exists (A : TreeAut S Q O R k d) (b : ℕ) (h : ¬ Universal A b) :
    ∃ m, hasGraph A b m := by
  unfold Universal at h
  obtain ⟨_,loss⟩ := not_forall.mp h
  exact fold_tree loss

def findGraph (A : TreeAut S Q O R k d) (b : ℕ) (h : ¬ Universal A b) :
    {C : Diagram S Q k d b // Correct A C} :=
  let existsGraph := graph_exists A b h
  let m := Nat.find existsGraph
  have ok : ∃ C : Compact S Q k d b m, Correct A (expandGraph C) := Nat.find_spec existsGraph
  let chosen := selectFinite ok
  ⟨expandGraph chosen.val,chosen.property⟩

-- The search evaluates only finite transition tests. The existence proof
-- justifies termination and supplies no input to the enumeration.
def searchDiagram (A : TreeAut S Q O R k d) (b : ℕ) (h : ¬ Universal A b) :
    Diagram S Q k d b :=
  (findGraph A b h).val

theorem search_correct (A : TreeAut S Q O R k d) (b : ℕ) (h : ¬ Universal A b) :
    Correct A (searchDiagram A b h) :=
  (findGraph A b h).property

def counterexample (A : TreeAut S Q O R k d) (fail : ¬ ∃ n, Universal A n) (b : ℕ) :
    Σ m, Generator S (Fin m) :=
  let C := searchDiagram A b (fun h => fail ⟨b,h⟩)
  ⟨C.1,graphOf C⟩

theorem regular_counterexamples [Nonempty R] (A : TreeAut S Q O R k d) (fail : ¬ ∃ n, Universal A n) (b : ℕ) :
    ¬ D A (unfoldTree (counterexample A fail b).2) b :=
  diagram_sound (search_correct A b (fun h => fail ⟨b,h⟩))

end Parity
