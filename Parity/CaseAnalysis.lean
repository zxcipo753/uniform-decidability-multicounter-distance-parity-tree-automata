module
public import Parity.UniformLevel

@[expose] public section
namespace Parity
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 65536

variable {I C B D E : Type} [Primcodable C] [Primcodable B] [Primcodable D] [Primcodable E]
  {c : I → C} {f : I → B}

theorem Via.sub (h : Via c f) {J : Type} (r : J → I) : Via (c ∘ r) (fun j => f (r j)) :=
  h.pull r (.base _)

theorem Via.finite [Finite B] (h : Via c f) (g : B → D) :
    Via c (fun i => g (f i)) := h.map (Primrec.dom_finite g)

theorem Via.choose {f : I → Bool} (h : Via c f) {x y : I → D}
    (u : Via c x) (v : Via c y) : Via c (fun i => if f i then x i else y i) :=
  h.test.branch u v

theorem Via.split {g : I → E} {p : I → Prop} (h : Testable c p)
    (l : ∀ (J : Type) (r : J → I), (∀ j, p (r j)) → Via (c ∘ r) (g ∘ r))
    (t : ∀ (J : Type) (r : J → I), (∀ j, ¬ p (r j)) → Via (c ∘ r) (g ∘ r)) :
    Via c g := by
  obtain ⟨a,u,e⟩ := l {i // p i} Subtype.val Subtype.property
  obtain ⟨b,v,s⟩ := t {i // ¬p i} Subtype.val Subtype.property
  obtain ⟨w,k,d⟩ := h
  refine ⟨_,Primrec.ite k u v,fun i => ?_⟩
  split
  · rename_i y; exact e ⟨i,(d i).mp y⟩
  · rename_i y; exact s ⟨i,mt (d i).mpr y⟩

theorem Via.fixedCases [Finite B] (h : Via c f) (g : I → B → E)
    (m : ∀ b, Via c (fun i => g i b)) : Via c (fun i => g i (f i)) := by
  let := Fintype.ofFinite B
  have aux (s : Finset B) {J : Type} (r : J → I) (u : ∀ j, f (r j) ∈ s) :
      Via (c ∘ r) (fun j => g (r j) (f (r j))) := by
    induction s using Finset.induction_on generalizing J with
    | empty =>
      have no (j : J) : False := Finset.notMem_empty _ (u j)
      by_cases ne : Nonempty B
      · exact ((m ne.some).sub r).eqv fun j => (no j).elim
      obtain ⟨w,hw,_⟩ := h
      exact ⟨_,(Primrec.dom_finite (fun b : B => (ne ⟨b⟩).elim : B → E)).comp hw,fun j => (no j).elim⟩
    | @insert b s _ ih =>
      apply Via.split ((h.sub r).rel (.fix b) Primrec.eq)
      · intro K t e
        exact ((m b).sub (r ∘ t)).eqv fun j => congrArg (g (r (t j))) (e j).symm
      intro K t e
      exact ih (r ∘ t) fun j => (Finset.mem_insert.mp (u _)).resolve_left (e j)
  exact aux Finset.univ id (fun _ => Finset.mem_univ _)

variable {X Y : I → Type} {a : ∀ i, Book (X i) B} {b : ∀ i, Book (Y i) D}

theorem Via.optCases [Nonempty B] (a : ∀ i, Book (X i) B) (x : ∀ i, Option (X i))
    (h : Via c (fun i => (a i).opt.key (x i))) (g : ∀ i, Option (X i) → E)
    (l : Via c (fun i => g i none))
    (t : ∀ (J : Type) (r : J → I) (y : ∀ j, X (r j)),
      Via (c ∘ r) (fun j => (a (r j)).key (y j)) → Via (c ∘ r) (fun j => g (r j) (some (y j)))) :
    Via c (fun i => g i (x i)) := by
  have test : Testable c (fun i => x i = none) :=
    (h.rel (.fix none) Primrec.eq).eqv fun i => by cases x i <;> simp [Book.opt]
  apply Via.split test
  · intro J r e
    exact (l.sub r).eqv fun j => congrArg (g (r j)) (e j).symm
  intro J r e
  choose y eq using fun j => Option.ne_none_iff_exists'.mp (e j)
  have s : Via (c ∘ r) (fun j => (a (r j)).key (y j)) :=
    (h.sub r).get fun j => by rw [eq]; rfl
  exact (t J r y s).eqv fun j => congrArg (g (r j)) (eq j).symm

theorem Via.sumCases [Nonempty B] [Nonempty D] (a : ∀ i, Book (X i) B)
    (b : ∀ i, Book (Y i) D) (x : ∀ i, X i ⊕ Y i)
    (h : Via c (fun i => ((a i).sum (b i)).key (x i))) (g : ∀ i, X i ⊕ Y i → E)
    (l : ∀ (J : Type) (r : J → I) (y : ∀ j, X (r j)),
      Via (c ∘ r) (fun j => (a (r j)).key (y j)) → Via (c ∘ r) (fun j => g (r j) (.inl (y j))))
    (t : ∀ (J : Type) (r : J → I) (y : ∀ j, Y (r j)),
      Via (c ∘ r) (fun j => (b (r j)).key (y j)) → Via (c ∘ r) (fun j => g (r j) (.inr (y j)))) :
    Via c (fun i => g i (x i)) := by
  have pr : Primrec (fun s : B ⊕ D => Sum.casesOn (motive := fun _ => Bool) s (fun _ => true) (fun _ => false)) :=
    Primrec.sumCasesOn .id (.const _) (.const _)
  have test : Testable c (fun i => ∃ y, x i = .inl y) :=
    (h.map pr).test.eqv fun i => by cases x i <;> simp [Book.sum]
  apply Via.split test
  · intro J r e
    choose y eq using e
    have v : Primrec (fun s : B ⊕ D => Sum.casesOn (motive := fun _ => B) s id (fun _ => Classical.ofNonempty : D → B)) :=
      Primrec.sumCasesOn .id .right (.const _)
    have u := (h.sub r).map v
    refine (l J r y (u.eqv fun j => ?_)).eqv fun j => congrArg (g (r j)) (eq j).symm
    rw [eq]; rfl
  intro J r e
  have side (j : J) : ∃ y, x (r j) = .inr y := by
    cases eq : x (r j) with
    | inl u => exact (e j ⟨u,eq⟩).elim
    | inr u => exact ⟨_,rfl⟩
  choose y eq using side
  have v : Primrec (fun s : B ⊕ D => Sum.casesOn (motive := fun _ => D) s (fun _ => Classical.ofNonempty : B → D) id) :=
    Primrec.sumCasesOn .id (.const _) .right
  have u := (h.sub r).map v
  refine (t J r y (u.eqv fun j => ?_)).eqv fun j => congrArg (g (r j)) (eq j).symm
  rw [eq]; rfl

theorem Via.someKey (h : Via c f) : Via c (fun i => some (f i)) := h.map Primrec.option_some
theorem Via.inlKey (h : Via c f) (D : Type) [Primcodable D] :
    Via c (fun i => Sum.inl (f i) : I → B ⊕ D) := h.map Primrec.sumInl
theorem Via.inrKey (h : Via c f) (D : Type) [Primcodable D] :
    Via c (fun i => Sum.inr (f i) : I → D ⊕ B) := h.map Primrec.sumInr

end
end Parity
