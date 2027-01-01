module
public import Parity.MarkInduction

@[expose] public section
namespace Parity
variable {X A R B : Type} {E : Arena X A R} {N n d h W K : ℕ}
  {loc : X → List B} {x y : X} {u : A} {r : R} {a : Fin (d+1)}

def nextReg (E : Arena X A R) (x : X) (a : Fin (d+1)) (u : A) (r : R) : Fin (d+1) :=
  match E.cmd u with
  | .reset => 0
  | _ => ⟨min d (max a.val (E.priority x u r)),Nat.lt_succ_of_le (min_le_left _ _)⟩

def augment (E : Arena X A R) (d : ℕ) : Arena (X × Fin (d+1)) A R where
  offer x := E.offer x.1
  cmd := E.cmd
  ok x := E.ok x.1
  dest x u r := (E.dest x.1 u r).map (fun y => (y,nextReg E x.1 x.2 u r))
  priority x := E.priority x.1
  mark x u r := max x.2.val (E.priority x.1 u r)

theorem product_destination {z w : X × Fin (d+1)}
    (g : (augment E d).dest z u r = some w) :
    E.dest z.1 u r = some w.1 ∧ w.2 = nextReg E z.1 z.2 u r := by
  obtain ⟨y,t,rfl⟩ := Option.map_eq_some_iff.mp g
  exact ⟨t,rfl⟩

theorem product_registered (bd : BoundedPriorities E d) :
    Registered (augment E d) d (fun z => z.2.val) := by
  intro z u r w o dst
  obtain ⟨old,eq⟩ := product_destination dst
  have cap := max_le (Nat.le_of_lt_succ z.2.isLt) (bd _ _ _ _ o old)
  cases k : E.cmd u <;> simp [resetMark,augment,k,eq,nextReg,cap]

theorem product_width (width : Narrow loc (fun _ => True) W) (d : ℕ) :
    Narrow (fun z : X × Fin (d+1) => loc z.1) (fun _ => True) ((d+1)*W) := by
  intro v
  have eq : bundle (fun z : X × Fin (d+1) => loc z.1) (fun _ => True) v =
      bundle loc (fun _ => True) v ×ˢ (Set.univ : Set (Fin (d+1))) := by
    ext z
    simp [bundle]
  rw [eq,Set.ncard_prod,Set.ncard_univ,Nat.card_fin,Nat.mul_comm (d+1)]
  exact ⟨(width v).1.prod (Set.finite_univ),Nat.mul_le_mul_right _ (width v).2⟩

theorem product_levels (lev : Levels E h) (d : ℕ) : Levels (augment E d) h := by
  refine ⟨fun z x => lev.1 z x.1,?_⟩
  intro z u L o eq
  apply nested_mono _ (lev.2 z.1 u L o eq)
  rintro M ⟨v,h,e,k,t,p⟩ _
  change E.cmd u = .inner L at eq
  exact ⟨v,h,e,k,by funext r; simp [augment,t,nextReg,eq,e,p],p⟩

theorem product_win (g : Defender E N x (fresh 0)) (a : Fin (d+1)) :
    Defender (augment E d) N (x,a) (fresh 0) := by
  obtain ⟨I,T,V,j,h,w⟩ := g
  let f := fun c : State (X × Fin (d+1)) I => (⟨c.point.1,c.slot,c.counts⟩ : State X I)
  let S : Table (X × Fin (d+1)) A R I := fun z => T z.1
  refine ⟨I,S,V ∘ f,j,⟨?_,?_⟩,w⟩
  · intro c u t v l
    have z := h.reply (f c) u t v l
    exact ⟨z.1,fun y dst => z.2 _ (product_destination dst).1⟩
  · intro c p m path
    choose u t y l dst eq pr _ using fun i => (path i).2
    apply h.infinite (f ∘ c) p (fun i => resetMark E (f (c i)).point (u i)
      (ans T (f (c i)) (u i) (t i)).1)
    intro i
    exact ⟨(path i).1,u i,t i,(y i).1,l i,(product_destination (dst i)).1,
      by rw [Function.comp_apply,eq]; rfl,pr i,rfl⟩

theorem erase_register (g : Follow (augment E d) N n K) : Follow E N n ((d+1)*K) := by
  obtain ⟨T,V,h,entry⟩ := g
  let pair : (Fin (d+1) × Fin K) ≃ Fin ((d+1)*K) :=
    Fintype.equivFinOfCardEq (by simp)
  let f := fun c : State X (Fin ((d+1)*K)) =>
    (⟨(c.point,(pair.symm c.slot).1),(pair.symm c.slot).2,c.counts⟩ : State (X × Fin (d+1)) (Fin K))
  let S : Table X A R (Fin ((d+1)*K)) := fun x i u t =>
    let a := (pair.symm i).1
    let r := T (x,a) (pair.symm i).2 u t
    (r.1,pair (nextReg E x a u r.1,r.2))
  let child := fun (c : State X (Fin ((d+1)*K))) u t (y : X) =>
    (y,nextReg E c.point (pair.symm c.slot).1 u (ans S c u t).1)
  have eq : ∀ c u t y, f (nextState E S c u t y) =
      nextState (augment E d) T (f c) u t (child c u t y) := by
    intro c u t y
    simp only [nextState,f,S,child,ans,Equiv.symm_apply_apply,augment]
  have dst : ∀ c u t y, E.dest c.point u (ans S c u t).1 = some y →
      (augment E d).dest (f c).point u (ans T (f c) u t).1 = some (child c u t y) := by
    intro c u t y z
    exact Option.map_eq_some_iff.mpr ⟨y,z,rfl⟩
  refine ⟨S,V ∘ f,⟨?_,?_⟩,?_⟩
  · intro c u t v l
    have q := h.reply (f c) u t v l
    refine ⟨q.1,fun y b => ?_⟩
    rw [Function.comp_apply,eq]
    exact q.2 _ (dst _ _ _ _ b)
  · intro c p m path
    choose u t y legal z same pr _ using fun j => (path j).2
    apply h.infinite (f ∘ c) p (fun i =>
      resetMark (augment E d) (f (c i)).point (u i) (ans T (f (c i)) (u i) (t i)).1)
    intro i
    exact ⟨(path i).1,u i,t i,child (c i) (u i) (t i) (y i),legal i,dst _ _ _ _ (z i),
      by rw [Function.comp_apply,same,eq]; rfl,pr i,rfl⟩
  · intro x w
    obtain ⟨i,q⟩ := entry _ (product_win w 0)
    exact ⟨pair (0,i),by simpa only [Function.comp_apply,f,Equiv.symm_apply_apply] using q⟩

end Parity
