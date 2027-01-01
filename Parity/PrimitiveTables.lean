module
public import Parity.FiniteCodes

@[expose] public section
namespace Parity
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {I J C B D E : Type} [Primcodable C] [Primcodable B] [Primcodable D] [Primcodable E]
  {c : I → C} {z : J → E}

-- Realizers are total on all ambient inputs. Correctness is required on the indicated family.
def Via (c : I → C) (f : I → B) := ∃ g : C → B, Primrec g ∧ ∀ i, g (c i) = f i
def Testable (c : I → C) (p : I → Prop) := ∃ g : C → Prop, PrimrecPred g ∧ ∀ i, g (c i) ↔ p i

variable {f : I → B} {g : I → D} {p q : I → Prop}

theorem Via.base (c : I → C) : Via c c := ⟨id,.id,fun _ => rfl⟩
theorem Via.fix (b : B) : Via c (fun _ => b) := ⟨_,.const b,fun _ => rfl⟩
theorem via_id {f : C → B} (h : Via id f) : Primrec f := by
  obtain ⟨_,u,e⟩ := h
  exact u.of_eq e
theorem test_id {p : C → Prop} (h : Testable id p) : PrimrecPred p := by
  obtain ⟨_,u,e⟩ := h
  exact u.of_eq e
theorem Via.eqv {t : I → B} (h : Via c f) (e : ∀ i, f i = t i) : Via c t :=
  funext e ▸ h
theorem Testable.eqv (h : Testable c p) (e : ∀ i, p i ↔ q i) : Testable c q :=
  (show p = q from funext fun i => propext (e i)) ▸ h

theorem Via.pull (h : Via c f) (r : J → I) (u : Via z (fun j => c (r j))) :
    Via z (fun j => f (r j)) := by
  obtain ⟨a,ha,e⟩ := h
  obtain ⟨b,hb,t⟩ := u
  exact ⟨_,ha.comp hb,fun j => by rw [t,e]⟩

theorem Via.map (h : Via c f) {u : B → D} (v : Primrec u) : Via c (fun i => u (f i)) := by
  obtain ⟨_,a,e⟩ := h
  exact ⟨_,v.comp a,fun i => by rw [e]⟩

theorem Via.both (h : Via c f) (l : Via c g) : Via c (fun i => (f i,g i)) := by
  obtain ⟨_,a,e⟩ := h
  obtain ⟨_,b,t⟩ := l
  exact ⟨_,a.pair b,fun i => by rw [e,t]⟩

theorem Via.op (h : Via c f) (l : Via c g) {u : B → D → E} (v : Primrec₂ u) :
    Via c (fun i => u (f i) (g i)) := (h.both l).map (v.comp .fst .snd)

theorem Via.left {f : I → B × D} (h : Via c f) : Via c (fun i => (f i).1) := h.map .fst
theorem Via.right {f : I → B × D} (h : Via c f) : Via c (fun i => (f i).2) := h.map .snd
theorem Via.rel (h : Via c f) (l : Via c g) {r : B → D → Prop} (v : PrimrecRel r) :
    Testable c (fun i => r (f i) (g i)) := by
  obtain ⟨_,a,e⟩ := h
  obtain ⟨_,b,t⟩ := l
  exact ⟨_,v.comp a b,fun i => by rw [e,t]⟩
theorem Via.test {f : I → Bool} (h : Via c f) : Testable c (fun i => f i = true) :=
  h.rel (.fix true) Primrec.eq
theorem Testable.dec (h : Testable c p) [DecidablePred p] :
    Via c (fun i => decide (p i)) := by
  obtain ⟨u,v,e⟩ := h
  exact ⟨_,v.decide,fun i => by simp [e]⟩
theorem Testable.neg (h : Testable c p) : Testable c (fun i => ¬p i) := by
  obtain ⟨_,v,e⟩ := h
  exact ⟨_,v.not,fun i => not_congr (e i)⟩
theorem Testable.conj (h : Testable c p) (k : Testable c q) :
    Testable c (fun i => p i ∧ q i) := by
  obtain ⟨_,a,e⟩ := h
  obtain ⟨_,b,t⟩ := k
  exact ⟨_,a.and b,fun i => and_congr (e i) (t i)⟩
theorem Testable.imp (h : Testable c p) (k : Testable c q) :
    Testable c (fun i => p i → q i) :=
  (h.conj k.neg).neg.eqv fun _ => by simp

theorem Testable.branch (h : Testable c p) [DecidablePred p] {u : I → B}
    (a : Via c f) (b : Via c u) : Via c (fun i => if p i then f i else u i) := by
  obtain ⟨_,r,e⟩ := a
  obtain ⟨_,s,t⟩ := b
  obtain ⟨_,v,w⟩ := h
  exact ⟨_,Primrec.ite v r s,fun i => by simp [e,t,w]⟩

theorem Via.get [Nonempty B] {x : I → Option B} (h : Via c x) (e : ∀ i, x i = some (f i)) :
    Via c f := by
  exact (h.op (.fix (Classical.ofNonempty : B)) Primrec.option_getD).eqv fun i => by simp [e]

theorem Via.applyTable [DecidableEq B] {X Y : I → Type} {a : ∀ i, Book (X i) B}
    {b : ∀ i, Book (Y i) D} {u : ∀ i, X i → Y i} {x : ∀ i, X i}
    (h : Via c (fun i => ((a i).arr (b i)).key (u i)))
    (v : Via c (fun i => (a i).key (x i))) [Nonempty D] :
    Via c (fun i => (b i).key (u i (x i))) :=
  ((v.op h Primrec.listLookup).op (.fix (Classical.ofNonempty : D)) Primrec.option_getD).eqv
    fun i => by
      change ((tabulate (a i) (b i) (u i) (a i).items).lookup _).getD _ = _
      rw [tab_read _ _ _ _ (book_mem _ _)]
      rfl

theorem Via.all {X : I → Type} (a : ∀ i, Book (X i) B)
    (h : Via c (fun i => (a i).keys)) (p : ∀ i, X i → Prop)
    (test : Testable (fun j : Σ i, X i => (c j.1,(a j.1).key j.2)) (fun j => p j.1 j.2)) :
    Testable c (fun i => ∀ x, p i x) := by
  obtain ⟨u,v,e⟩ := test
  obtain ⟨g,r,t⟩ := h
  have pr : PrimrecRel (fun y b => u (b,y)) := v.comp (Primrec.snd.pair .fst)
  refine ⟨_,pr.forall_mem_list.comp r .id,fun i => ?_⟩
  change (∀ y ∈ g (c i), u (c i,y)) ↔ _
  rw [t]
  constructor
  · exact fun k x => (e ⟨i,x⟩).mp (k _ (((a i).valid _).mpr ⟨x,rfl⟩))
  intro k y hy
  obtain ⟨x,rfl⟩ := ((a i).valid _).mp hy
  exact (e ⟨i,x⟩).mpr (k x)

theorem Via.ex {X : I → Type} (a : ∀ i, Book (X i) B)
    (h : Via c (fun i => (a i).keys)) (p : ∀ i, X i → Prop)
    (test : Testable (fun j : Σ i, X i => (c j.1,(a j.1).key j.2)) (fun j => p j.1 j.2)) :
    Testable c (fun i => ∃ x, p i x) :=
  (Via.all a h (fun i x => ¬p i x) test.neg).neg.eqv fun _ => by simp

theorem Via.rows {X : I → Type} (a : ∀ i, Book (X i) B)
    (h : Via c (fun i => (a i).keys)) (f : ∀ i, X i → D)
    (test : Via (fun j : Σ i, X i => (c j.1,(a j.1).key j.2)) (fun j => f j.1 j.2)) :
    Via c (fun i => (a i).items.map (f i)) := by
  obtain ⟨u,v,e⟩ := test
  obtain ⟨g,r,t⟩ := h
  refine ⟨_,Primrec.list_map r v.to₂,fun i => ?_⟩
  dsimp only at t ⊢
  rw [t,← book_keys,List.map_map]
  exact List.map_congr_left fun x _ => e ⟨i,x⟩

theorem prim_grid : Primrec₂ (grid (B := B) (D := D)) := by
  unfold grid
  refine Primrec.list_foldr (h := fun (x : List B × List D) (y : B × List (List (B × D))) =>
    x.2.flatMap fun d => y.2.map (List.cons (y.1,d))) Primrec.fst (Primrec.const [[]]) ?_
  refine Primrec.list_flatMap (Primrec.snd.comp .fst) ?_
  exact Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp .fst))
    (Primrec.list_cons.comp
      ((Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp .fst))).pair
        (Primrec.snd.comp .fst)) .snd)

theorem prim_cart : Primrec₂ (fun (s : List B) (t : List D) =>
    s.flatMap fun x => t.map (Prod.mk x)) :=
  Primrec.list_flatMap .fst (Primrec.list_map (Primrec.snd.comp .fst)
    ((Primrec.snd.comp .fst).pair .snd))

theorem prim_opt : Primrec (fun s : List B => none :: s.map some) :=
  Primrec.list_cons.comp (.const _) (Primrec.list_map .id (Primrec.option_some.comp .snd))

theorem prim_sum : Primrec₂ (fun (s : List B) (t : List D) =>
    s.map Sum.inl ++ t.map Sum.inr) :=
  Primrec.list_append.comp (Primrec.list_map .fst (Primrec.sumInl.comp .snd))
    (Primrec.list_map .snd (Primrec.sumInr.comp .snd))

end
end Parity
