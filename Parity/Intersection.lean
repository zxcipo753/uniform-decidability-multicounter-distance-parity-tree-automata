module
public import Parity.RelativeBounds

@[expose] public section
namespace Parity
variable {S Q O R Z U V X Y H : Type} {d e g : ℕ}

def embedMove (f : Q → X) (le : d ≤ g) (a : Bool × Q × Fin (d+1) × (Fin 0 → Fin 3)) :=
  (a.1,f a.2.1,(⟨a.2.2.1.val,by have := a.2.2.1.isLt; omega⟩ : Fin (g+1)),a.2.2.2)

def bothAut (A : TreeAut S Q O R 0 d) (B : TreeAut S Z U V 0 e) :
    TreeAut S (Option (Q ⊕ Z)) (O × U) (Bool × R × V) 0 (d+e) :=
  ⟨none,fun a x o r =>
    let l := fun q => embedMove (fun q' => some (Sum.inl q')) (Nat.le_add_right d e)
      (A.next a q o.1 r.2.1)
    let h := fun z => embedMove (fun z' => some (Sum.inr z')) (Nat.le_add_left e d)
      (B.next a z o.2 r.2.2)
    match x with
    | none => if r.1 then l A.start else h B.start
    | some (.inl q) => l q
    | some (.inr z) => h z⟩

theorem follow_component (A : TreeAut S Q O R 0 d) (B : TreeAut S X Y H 0 g)
    (f : Q → X) (le : d ≤ g) (offer : Y → O) (reply : H → R)
    (step : ∀ a q y h, B.next a (f q) y h =
      embedMove f le (A.next a q (offer y) (reply h)))
    (t : Tree S) (s : Runner O R) (z : Runner Y H) (u : ℕ → H)
    (atRoot : ∀ a y, B.next a B.start y (u 0) =
      embedMove f le (A.next a A.start (offer y) (reply (u 0))))
    (same : ∀ i, offer (z (past u i)) = s (past (reply ∘ u) i)) :
    (fun i => (edge B t z (past u i) (u i)).2.2.1.val) =
      fun i => (edge A t s (past (reply ∘ u) i) (reply (u i))).2.2.1.val := by
  have eq : ∀ i, edge B t z (past u i) (u i) =
      embedMove f le (edge A t s (past (reply ∘ u) i) (reply (u i))) := by
    intro i
    induction i with
    | zero =>
      unfold edge
      rw [← same]
      exact atRoot _ _
    | succ i ih =>
      have loc : location B t z (past u (i+1)) =
          ((location A t s (past (reply ∘ u) (i+1))).1,
            f (location A t s (past (reply ∘ u) (i+1))).2) := by
        have data : ∀ j, location B t z (past u j) =
            ((location A t s (past (reply ∘ u) j)).1,
              if j = 0 then B.start else f (location A t s (past (reply ∘ u) j)).2) := by
          intro j
          induction j with
          | zero => simp [past,location]
          | succ j hj =>
            rw [past,location,past,location,hj,← same]
            by_cases h : j = 0
            · subst j
              simp only [↓reduceIte,Nat.succ_ne_zero,atRoot,Function.comp_apply]
              rfl
            simp only [ite_eq_right h,Nat.succ_ne_zero,↓reduceIte,step,Function.comp_apply]
            rfl
        simpa only [Nat.succ_ne_zero,↓reduceIte] using data (i+1)
      unfold edge
      rw [loc,← same]
      exact step _ _ _ _
  funext i
  rw [eq]; rfl

theorem past_map (u : ℕ → H) (f : H → R) (i : ℕ) : (past u i).map f = past (f ∘ u) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [past,List.map_cons,ih]; rfl

theorem both_exact [Nonempty R] [Nonempty V] (A : TreeAut S Q O R 0 d)
    (B : TreeAut S Z U V 0 e) (t : Tree S) :
    D (bothAut A B) t 0 ↔ D A t 0 ∧ D B t 0 := by
  let C := bothAut A B
  let left := fun r : Bool × R × V => r.2.1
  let right := fun r : Bool × R × V => r.2.2
  have l := follow_component A C (fun q => some (.inl q)) (Nat.le_add_right d e)
    Prod.fst left (fun _ _ _ _ => rfl) t
  have h := follow_component B C (fun z => some (.inr z)) (Nat.le_add_left e d)
    Prod.snd right (fun _ _ _ _ => rfl) t
  constructor
  · rintro ⟨z,good,_⟩
    obtain ⟨r⟩ := ‹Nonempty R›
    obtain ⟨v⟩ := ‹Nonempty V›
    let a := fun b : R => (true,b,v)
    let c := fun b : V => (false,r,b)
    let s := fun p : List R => (z (p.map a)).1
    let y := fun p : List V => (z (p.map c)).2
    refine ⟨⟨s,fun u => ?_,fun _ j => Fin.elim0 j⟩,⟨y,fun u => ?_,fun _ j => Fin.elim0 j⟩⟩
    · have w := good (a ∘ u)
      rw [l s z (a ∘ u) (fun _ _ => rfl) (fun i => by
        unfold s; rw [past_map]; rfl)] at w
      exact w
    have w := good (c ∘ u)
    rw [h y z (c ∘ u) (fun _ _ => rfl) (fun i => by
      unfold y; rw [past_map]; rfl)] at w
    exact w
  rintro ⟨⟨s,w,_⟩,⟨y,v,_⟩⟩
  let z := fun p : List (Bool × R × V) => (s (p.map left),y (p.map right))
  refine ⟨z,fun u => ?_,fun _ j => Fin.elim0 j⟩
  by_cases b : (u 0).1 = true
  · rw [l s z u (fun a o => by simp only [C,bothAut,b,↓reduceIte]; rfl)
      (fun i => congrArg s (past_map u left i))]
    exact w (left ∘ u)
  rw [h y z u (fun a o => by simp only [C,bothAut,ite_eq_right b]; rfl)
    (fun i => congrArg y (past_map u right i))]
  exact v (right ∘ u)

end Parity
