module
public import Parity.Trigger
public import Parity.Infinite

@[expose] public section
namespace Parity

structure Monitor (A S : Type) where
  start : S
  next : S → A → S
  test : S → Bool

variable {A S T : Type}

def scan (F : Monitor A S) (u : List A) := u.foldl F.next F.start
def recognizes (F : Monitor A S) (u : List A) := F.test (scan F u) = true

theorem scan_extend (F : Monitor A S) (u : List A) (a : A) :
    scan F (u ++ [a]) = F.next (scan F u) a := by simp [scan]

def launch [DecidableEq T] (G : Monitor A T) (b : Bool) (s : Finset T) :=
  if b then insert G.start s else s

def concatenate [DecidableEq T] (F : Monitor A S) (G : Monitor A T) : Monitor A (S × Finset T) :=
  ⟨(F.start,launch G (F.test F.start) ∅),
    fun s a =>
      let x := F.next s.1 a
      (x,launch G (F.test x) (s.2.image fun t => G.next t a)),
    fun s => decide (∃ t ∈ s.2, G.test t = true)⟩

theorem launched [DecidableEq T] {G : Monitor A T} {b : Bool} {t : T} {s : Finset T} :
    t ∈ launch G b s ↔ (b = true ∧ t = G.start) ∨ t ∈ s := by
  cases b <;> simp [launch]

theorem scan_splits [DecidableEq T] (F : Monitor A S) (G : Monitor A T) (u : List A) :
    (scan (concatenate F G) u).1 = scan F u ∧
    ∀ t, t ∈ (scan (concatenate F G) u).2 ↔
      ∃ v w, u = v ++ w ∧ recognizes F v ∧ scan G w = t := by
  induction u using List.reverseRec with
  | nil =>
    refine ⟨rfl,fun t => ?_⟩
    change t ∈ launch G (F.test F.start) ∅ ↔ _
    rw [launched]
    constructor
    · rintro (⟨p,rfl⟩|m)
      · exact ⟨[],[],rfl,p,rfl⟩
      · simp at m
    · rintro ⟨v,w,eq,p,rfl⟩
      obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp eq.symm
      exact Or.inl ⟨p,rfl⟩
  | append_singleton u a ih =>
    rw [scan_extend,scan_extend]
    change (F.next (scan (concatenate F G) u).1 a = _) ∧ ∀ t, t ∈ launch G
      (F.test (F.next (scan (concatenate F G) u).1 a))
      ((scan (concatenate F G) u).2.image fun s => G.next s a) ↔ _
    refine ⟨congrArg (fun s => F.next s a) ih.1,fun t => ?_⟩
    rw [launched,ih.1,Finset.mem_image]
    constructor
    · rintro (⟨p,rfl⟩|⟨s,m,rfl⟩)
      · exact ⟨u++[a],[],by simp,by rw [recognizes,scan_extend]; exact p,rfl⟩
      · obtain ⟨v,w,rfl,h,rfl⟩ := (ih.2 s).mp m
        exact ⟨v,w++[a],by simp,h,scan_extend ..⟩
    · rintro ⟨v,w,eq,p,rfl⟩
      cases w using List.reverseRec with
      | nil =>
        rw [List.append_nil] at eq
        subst v
        rw [recognizes,scan_extend] at p
        exact Or.inl ⟨p,rfl⟩
      | append_singleton w z =>
        rw [← List.append_assoc] at eq
        obtain ⟨rfl,same⟩ := (List.append_eq_append_iff_of_size_eq_right (show [a].length = [z].length from rfl)).mp eq
        obtain rfl := List.singleton_inj.mp same
        exact Or.inr ⟨_,(ih.2 _).mpr ⟨v,w,rfl,p,rfl⟩,(scan_extend ..).symm⟩

theorem recognizes_concat [DecidableEq T] (F : Monitor A S) (G : Monitor A T) (u : List A) :
    recognizes (concatenate F G) u ↔
      ∃ v w, u = v ++ w ∧ recognizes F v ∧ recognizes G w := by
  change decide (∃ t ∈ (scan (concatenate F G) u).2, G.test t = true) = true ↔ _
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨t,m,h⟩
    obtain ⟨v,w,eq,p,rfl⟩ := (scan_splits F G u).2 t |>.mp m
    exact ⟨v,w,eq,p,h⟩
  · rintro ⟨v,w,eq,p,q⟩
    exact ⟨_,((scan_splits F G u).2 _).mpr ⟨v,w,eq,p,rfl⟩,q⟩

variable {M : Type} [Monoid M]

def prodTest [DecidableEq M] (x : M) (need : Bool) : Monitor M (M × Bool) :=
  ⟨(1,false),fun s a => (s.1 * a,true),fun s => decide (s.1 = x ∧ (need = true → s.2 = true))⟩

theorem product_scan [DecidableEq M] (x : M) (need : Bool) (u : List M) :
    recognizes (prodTest x need) u ↔ u.prod = x ∧ (need = true → u ≠ []) := by
  have eq : scan (prodTest x need) u = (u.prod,decide (u ≠ [])) := by
    induction u using List.reverseRec with
    | nil => simp [scan,prodTest]
    | append_singleton u a ih => rw [scan_extend,ih]; simp [prodTest]
  rw [recognizes,eq]
  cases need <;> simp [prodTest]

abbrev PartState (M : Type) := M × Bool
abbrev JoinState (M : Type) (S : Type) := S × Finset (PartState M)
abbrev TestState (M : Type) :=
  JoinState M (JoinState M (JoinState M (JoinState M (PartState M))))

def listTest [DecidableEq M] (x f y : M) : Monitor M (TestState M) :=
  let mid := prodTest f true
  concatenate (concatenate (concatenate (concatenate (prodTest x false) mid) mid) mid)
    (prodTest y false)

theorem test_finite (M : Type) [Finite M] : Finite (M × M × M → TestState M) := by
  classical
  let _ := Fintype.ofFinite M
  let _ : Fintype (M × M × M → TestState M) := inferInstance
  infer_instance

def ThreeParts (x f y : M) (u : List M) :=
  ∃ a b c d e, u = a ++ b ++ c ++ d ++ e ∧ a.prod = x ∧ e.prod = y ∧
    b.prod = f ∧ b ≠ [] ∧ c.prod = f ∧ c ≠ [] ∧ d.prod = f ∧ d ≠ []

theorem list_test_correct [DecidableEq M] (x f y : M) (u : List M) :
    recognizes (listTest x f y) u ↔ ThreeParts x f y u := by
  simp only [listTest,recognizes_concat,product_scan,Bool.false_eq_true,false_implies,
    true_implies,and_true]
  constructor
  · rintro ⟨_,e,rfl,⟨_,d,rfl,⟨_,c,rfl,⟨a,b,rfl,hx,hb,nb⟩,hc,nc⟩,hd,nd⟩,hy⟩
    exact ⟨a,b,c,d,e,rfl,hx,hy,hb,nb,hc,nc,hd,nd⟩
  · rintro ⟨a,b,c,d,e,rfl,hx,hy,hb,nb,hc,nc,hd,nd⟩
    exact ⟨_,e,rfl,⟨_,d,rfl,⟨_,c,rfl,⟨a,b,rfl,hx,hb,nb⟩,hc,nc⟩,hd,nd⟩,hy⟩

def Factors (x f y : M) (u : List M) (r : ℕ) :=
  ∃ (a e : List M) (xs : List (List M)), u = a ++ xs.flatten ++ e ∧
    a.prod = x ∧ e.prod = y ∧ r ≤ xs.length ∧ ∀ v ∈ xs, v.prod = f ∧ v ≠ []

-- For idempotent f all factors after the second can be joined into one.
theorem list_test_all [DecidableEq M] {x f y : M} (ff : f*f = f) (u : List M) :
    recognizes (listTest x f y) u ↔ Factors x f y u 3 := by
  rw [list_test_correct]
  constructor
  · rintro ⟨a,b,c,d,e,rfl,hx,hy,hb,nb,hc,nc,hd,nd⟩
    exact ⟨a,e,[b,c,d],by simp,hx,hy,by simp,by simp [hb,nb,hc,nc,hd,nd]⟩
  · rintro ⟨a,e,xs,rfl,hx,hy,len,h⟩
    match xs with
    | b::c::d::ds =>
      have rest : ∀ z : List (List M), (∀ v ∈ z, v.prod = f ∧ v ≠ []) →
          d.prod = f → (d::z).flatten.prod = f := by
        intro z
        induction z using List.reverseRec with
        | nil => simp
        | append_singleton z w ih =>
          intro m hd
          rw [show d :: (z ++ [w]) = (d::z) ++ [w] from rfl,List.flatten_append,
            List.prod_append,ih (fun v u => m v (by simp [u])) hd]
          simp [(m w (by simp)).1,ff]
      refine ⟨a,b,c,(d::ds).flatten,e,by simp,hx,hy,(h b (by simp)).1,(h b (by simp)).2,
        (h c (by simp)).1,(h c (by simp)).2,rest _ (fun v m => h v (by simp [m]))
          (h d (by simp)).1,?_⟩
      exact List.append_ne_nil_of_left_ne_nil (h d (by simp)).2 _
    | [] | [_] | [_,_] => simp at len

end Parity
