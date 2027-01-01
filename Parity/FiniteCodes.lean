module
public import Parity.ModelSize

@[expose] public section
namespace Parity
open scoped Classical
noncomputable section

-- A finite type with distinct labels in a fixed ambient type.
structure Book (X B : Type) where
  key : X → B
  inj : Function.Injective key
  keys : List B
  unique : keys.Nodup
  valid : ∀ b, b ∈ keys ↔ ∃ x, key x = b

variable {X Y B D : Type}

def Book.items (a : Book X B) : List X :=
  a.keys.pmap (P := fun b => ∃ x, a.key x = b) (fun _ h => h.choose)
    (fun b h => (a.valid b).mp h)

theorem book_keys (a : Book X B) : a.items.map a.key = a.keys := by
  unfold Book.items
  rw [List.map_pmap]
  have h : (fun (b : B) (u : ∃ x, a.key x = b) => a.key u.choose) = fun b _ => b :=
    funext fun _ => funext fun p => p.choose_spec
  rw [h,List.pmap_eq_map]
  simp

theorem book_mem (a : Book X B) (x : X) : x ∈ a.items := by
  have h := (a.valid (a.key x)).mpr ⟨x,rfl⟩
  rw [← book_keys,List.mem_map] at h
  obtain ⟨_,hx,he⟩ := h
  exact a.inj he ▸ hx

def Book.fin (n : ℕ) : Book (Fin n) ℕ :=
  ⟨Fin.val,Fin.val_injective,List.range n,List.nodup_range,fun b => by
    rw [List.mem_range]; exact ⟨fun l => ⟨⟨b,l⟩,rfl⟩,by rintro ⟨x,rfl⟩; exact x.isLt⟩⟩

def Book.const (X : Type) [Fintype X] : Book X X :=
  ⟨id,Function.injective_id,Finset.univ.toList,Finset.nodup_toList _,by simp⟩

def Book.opt (a : Book X B) : Book (Option X) (Option B) :=
  ⟨Option.map a.key,by rintro (_|x) (_|y) e <;> simp_all [a.inj.eq_iff],
    none :: a.keys.map some,by simp [a.unique.map (Option.some_injective _)],
    fun b => by
      cases b with
      | none => exact ⟨fun _ => ⟨none,rfl⟩,fun _ => List.mem_cons_self ..⟩
      | some b =>
        simp only [List.mem_cons,List.mem_map,Option.some.injEq,reduceCtorEq,false_or,
          exists_eq_right,a.valid]
        exact ⟨by rintro ⟨x,rfl⟩; exact ⟨some x,rfl⟩,by rintro ⟨_|x,e⟩; contradiction; exact ⟨x,Option.some.inj e⟩⟩⟩

def Book.sum (a : Book X B) (b : Book Y D) : Book (X ⊕ Y) (B ⊕ D) :=
  ⟨Sum.map a.key b.key,by rintro (x|x) (y|y) e <;> simp_all [a.inj.eq_iff,b.inj.eq_iff],
    a.keys.map Sum.inl ++ b.keys.map Sum.inr,by
      refine List.nodup_append.mpr ⟨a.unique.map Sum.inl_injective,b.unique.map Sum.inr_injective,?_⟩
      simp,by
      intro t
      simp only [List.mem_append,List.mem_map,a.valid,b.valid]
      constructor
      · rintro (⟨_,⟨x,rfl⟩,rfl⟩|⟨_,⟨y,rfl⟩,rfl⟩)
        · exact ⟨.inl x,rfl⟩
        · exact ⟨.inr y,rfl⟩
      rintro ⟨x|y,rfl⟩
      · exact .inl ⟨_,⟨x,rfl⟩,rfl⟩
      · exact .inr ⟨_,⟨y,rfl⟩,rfl⟩⟩

theorem separate_lists {f : B → List D} {l : List B} (h : l.Nodup)
    (u : ∀ b, (f b).Nodup) (s : ∀ b c d, d ∈ f b → d ∈ f c → b = c) :
    (l.flatMap f).Nodup :=
  List.nodup_flatMap.mpr ⟨fun b _ => u b,h.imp fun {b c} ne _ hb hc => ne (s b c _ hb hc)⟩

def Book.prod (a : Book X B) (b : Book Y D) : Book (X × Y) (B × D) :=
  ⟨fun x => (a.key x.1,b.key x.2),fun _ _ e => Prod.ext (a.inj (congrArg Prod.fst e))
    (b.inj (congrArg Prod.snd e)),a.keys.flatMap fun t => b.keys.map (Prod.mk t),by
      apply separate_lists a.unique (fun _ => b.unique.map (by intro x y e; exact congrArg Prod.snd e))
      intro p q z hp hq
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hp
      obtain ⟨_,_,e⟩ := List.mem_map.mp hq
      exact congrArg Prod.fst e.symm,by
      intro t
      simp only [List.mem_flatMap,List.mem_map,a.valid,b.valid]
      exact ⟨by rintro ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,rfl⟩; exact ⟨(x,y),rfl⟩,
        by rintro ⟨⟨x,y⟩,rfl⟩; exact ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,rfl⟩⟩⟩

def grid (s : List B) (t : List D) : List (List (B × D)) :=
  s.foldr (fun b l => t.flatMap fun d => l.map (List.cons (b,d))) [[]]

theorem grid_unique (s : List B) {t : List D} (h : t.Nodup) : (grid s t).Nodup := by
  induction s with
  | nil => simp [grid]
  | cons x xs ih =>
    rw [grid,List.foldr_cons]
    apply separate_lists h (fun _ => ih.map (by intro a b e; exact (List.cons.inj e).2))
    intro p q z hp hq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨_,_,e⟩ := List.mem_map.mp hq
    exact congrArg Prod.snd (List.cons.inj e.symm).1

def tabulate (a : Book X B) (b : Book Y D) (f : X → Y) (s : List X) :=
  s.map fun x => (a.key x,b.key (f x))

theorem tab_read [DecidableEq B] (a : Book X B) (b : Book Y D) (f : X → Y)
    (s : List X) {x : X} (h : x ∈ s) :
    (tabulate a b f s).lookup (a.key x) = some (b.key (f x)) := by
  induction s with
  | nil => contradiction
  | cons y s ih =>
    by_cases e : x = y
    · subst y; simp [tabulate]
    have ne : a.key x ≠ a.key y := fun q => e (a.inj q)
    simp only [tabulate,List.map_cons,List.lookup_cons,beq_eq_false_iff_ne.mpr ne]
    exact ih ((List.mem_cons.mp h).resolve_left e)

theorem tab_all (a : Book X B) (b : Book Y D) (l : List (B × D)) :
    l ∈ grid a.keys b.keys ↔ ∃ f : X → Y, tabulate a b f a.items = l := by
  rw [← book_keys a]
  have nod : a.items.Nodup := List.Nodup.of_map a.key (by rw [book_keys]; exact a.unique)
  have aux (s : List X) (h : s.Nodup) (z : List (B × D)) :
      z ∈ grid (s.map a.key) b.keys ↔ ∃ f : (x : X) → x ∈ s → Y,
        s.pmap (P := fun x => x ∈ s) (fun x m => (a.key x,b.key (f x m))) (fun _ m => m) = z := by
    induction s generalizing z with
    | nil =>
      exact ⟨fun e => ⟨fun _ m => False.elim (by simp at m),by symm; simpa [grid] using e⟩,
        by rintro ⟨_,rfl⟩; exact List.mem_singleton_self _⟩
    | cons x s ih =>
      rw [List.nodup_cons] at h
      rw [List.map_cons,grid,List.foldr_cons,List.mem_flatMap]
      constructor
      · rintro ⟨d,hd,hz⟩
        obtain ⟨y,rfl⟩ := (b.valid _).mp hd
        obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
        obtain ⟨f,rfl⟩ := (ih h.2 w).mp hw
        let g := fun (u : X) (m : u ∈ x :: s) =>
          if e : u = x then y else f u ((List.mem_cons.mp m).resolve_left e)
        refine ⟨g,?_⟩
        rw [List.pmap_cons]
        congr 1
        · simp [g]
        apply List.pmap_congr_left
        intro u m
        have ne : u ≠ x := fun e => h.1 (e ▸ m)
        simp [g,ne]
      rintro ⟨f,rfl⟩
      rw [List.pmap_cons]
      exact ⟨_,(b.valid _).mpr ⟨f x (List.mem_cons_self ..),rfl⟩,
        List.mem_map.mpr ⟨_,(ih h.2 _).mpr ⟨fun u m => f u (List.mem_cons_of_mem x m),rfl⟩,by congr 1; apply List.pmap_congr_left; intros; rfl⟩⟩
  rw [aux _ nod]
  constructor
  · rintro ⟨f,rfl⟩
    refine ⟨fun x => f x (book_mem a x),?_⟩
    rw [tabulate,← List.pmap_eq_map (p := fun x => x ∈ a.items) (fun _ m => m)]
  rintro ⟨f,rfl⟩
  exact ⟨fun x _ => f x,List.pmap_eq_map _⟩

def Book.arr (a : Book X B) (b : Book Y D) : Book (X → Y) (List (B × D)) :=
  ⟨fun f => tabulate a b f a.items,by
    intro f g eq
    dsimp only at eq
    funext x
    have h := tab_read a b f _ (book_mem a x)
    rw [eq,tab_read a b g _ (book_mem a x)] at h
    exact b.inj (Option.some.inj h.symm),
    grid a.keys b.keys,grid_unique _ b.unique,tab_all a b⟩

end
end Parity
