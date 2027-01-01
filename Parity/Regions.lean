module
public import Parity.Phases

@[expose] public section
namespace Parity
open scoped Classical
variable {X A R B : Type} {E : Arena X A R} {e N n K w b c : ℕ}
  {G : Gauge X} {α : Rank} {D : X → Prop} {loc : X → List B} {f : X → Option Rank}

def offset (b : ℕ) (m : Option ℕ) := if m = none then b else 0

def domainTerms (G : Gauge X) (α : Rank) (b : ℕ) (D : X → Prop) : Terms X :=
  ⟨fun x => D x ∧ G.r x 0 < α,fun y m => G.r y (offset b m) < α,fun y _ => D y⟩

def bandTerms (G : Gauge X) (e a c : ℕ) (s : Bool) (θ : Rank) : Terms X :=
  segTerms e (fun x => test s θ (G.r x a)) (fun y m =>
    test s θ (G.r y (offset (a+c) m)) ∧ (m = some e → G.r y 0 < θ))

theorem band_patch [Nonempty R] {a : ℕ} {θ : Rank} {s : Bool}
    (repr : Represents G E N e) (room : a+(b+1) ≤ N)
    (small : ∀ U, Follow (stop E e U) b n K)
    (le : θ ≤ G.α) (strict : s = false → θ < G.α) :
    Nonempty (Patch E n K (bandTerms G e a (b+1) s θ)) := by
  have testEq : ∀ x i, Under E N e s θ x i ↔ test s θ (G.r x i) := by
    cases s
    · exact fun x i => repr.2.1 _ _ _ (strict rfl)
    · exact fun x i => repr.1 _ _ _ le
  obtain ⟨T,V,h,init⟩ := segment (a := a) (by omega : a+b+1 ≤ N) small s θ
  let U := (bandTerms G e a (b+1) s θ).give
  have imp : ∀ y m, guarantees E N e s θ (a+b+1) y m → U y m := by
    intro y m g
    cases m with
    | none =>
      have k := (testEq y (a+b+1)).mp g
      rw [Nat.add_assoc] at k
      exact ⟨k,by simp⟩
    | some j =>
      rw [guarantees] at g
      by_cases eq : j = e
      · rw [ite_eq_left eq] at g
        have t := (repr.1 _ _ _ le).mp g
        refine ⟨?_,fun _ => t⟩
        cases s
        · exact t.le
        · exact t
      · rw [ite_eq_right eq] at g
        exact ⟨(testEq _ _).mp g,by simp [eq]⟩
  apply patch_segment (U := U) (S := (bandTerms G e a (b+1) s θ).start)
  refine ⟨T,V,⟨?_,h.infinite⟩,fun x t => init x ((testEq _ _).mpr t)⟩
  intro z u t v l
  have r := h.reply z u t v l
  exact ⟨⟨r.1.1,fun y d => imp _ _ (r.1.2 y d)⟩,r.2⟩

inductive Lane (α : Rank)
  | waiting
  | small
  | primary (β : {γ : Rank // γ < α})
  | later (β : {γ : Rank // γ < α})
  | below (β : {γ : Rank // γ < α})
  | above

def bandMajor : Lane α → Rank
  | .primary β | .below β => β.val
  | _ => α

def bandMinor : Lane α → ℕ
  | .above => 4
  | .later _ => 3
  | .waiting => 2
  | .small | .primary _ => 1
  | .below _ => 0

def bandWidth (L K : ℕ) : Lane α → ℕ
  | .waiting | .primary _ | .later _ => K
  | _ => L

def bandCode (L K : ℕ) : Lane α → ℕ → ℕ
  | .small | .above => fun i => i
  | .below _ => fun i => L+i
  | .waiting => fun i => 2*L+i
  | .primary _ => fun i => 2*L+K+i
  | .later _ => fun i => 2*L+2*K+i

def waitGroup (G : Gauge X) (α : Rank) (D : X → Prop) (f : X → Option Rank) (b : ℕ) :=
  fun x => D x ∧ f x = none ∧ G.r x b < α

def lowGroup (G : Gauge X) (β : Rank) (D : X → Prop) (f : X → Option Rank) (b : ℕ) :=
  fun x => D x ∧ f x = some β ∧ G.r x b < β

def highGroup (G : Gauge X) (D : X → Prop) (f : X → Option Rank) (h : ℕ) :=
  fun x => D x ∧ ∃ β, f x = some β ∧ β < G.r x h

def occupied (G : Gauge X) (D : X → Prop) (f : X → Option Rank) (b c : ℕ) (x : X) :
    Lane α → Prop
  | .waiting => D x ∧ f x = none
  | .small => waitGroup G α D f b x
  | .primary β | .later β => D x ∧ f x = some β.val
  | .below β => lowGroup G β.val D f b x
  | .above => highGroup G D f (b+c) x

def laneTerms (G : Gauge X) (D : X → Prop) (f : X → Option Rank) (e b c : ℕ) :
    Lane α → Terms X
  | .waiting => bandTerms G e (b+c+c) c true α
  | .small => domainTerms G α b (waitGroup G α D f b)
  | .primary β => bandTerms G e b c false β.val
  | .later β => bandTerms G e (b+c) c false β.val
  | .below β => domainTerms G β.val b (lowGroup G β.val D f b)
  | .above => domainTerms G α b (highGroup G D f (b+c))

set_option maxHeartbeats 1200000 in
theorem lane_unique {x : X} {z w : Lane α} {L i j : ℕ}
    (a : occupied G D f b c x z) (d : occupied G D f b c x w)
    (u : i < bandWidth L K z) (v : j < bandWidth L K w)
    (eq : bandCode L K z i = bandCode L K w j) : z = w ∧ i = j := by
  cases z <;> cases w <;> simp only [bandWidth,bandCode] at u v eq
  all_goals try omega
  all_goals simp only [occupied,waitGroup,highGroup,lowGroup] at a d
  all_goals first
    | exact ⟨rfl,by omega⟩
    | obtain ⟨_,β,h,_⟩ := d; rw [a.2.1] at h; contradiction
    | obtain ⟨_,β,h,_⟩ := a; rw [d.2.1] at h; contradiction
    | have k := Subtype.ext (Option.some.inj (a.2.symm.trans d.2))
      rw [k]; exact ⟨rfl,by omega⟩
    | have k := Subtype.ext (Option.some.inj (a.2.1.symm.trans d.2.1))
      rw [k]; exact ⟨rfl,by omega⟩

theorem thin_regions {p : List B → Option Rank} (bound : Narrow loc D (w+1))
    (room : ∀ v, Room G (bundle loc D v) w b (b+c) α (p v)) :
    Narrow loc (waitGroup G α D (p ∘ loc) b) w ∧
    Narrow loc (highGroup G D (p ∘ loc) (b+c)) w ∧
    ∀ β, Narrow loc (lowGroup G β D (p ∘ loc) b) w := by
  refine ⟨?_,?_,?_⟩
  · intro v
    by_cases e : p v = none
    · have r := room v
      rw [e,Room] at r
      exact thin_side (F := fun x => G.r x b < α) bound
        (fun _ a => ⟨a.1,a.2.1⟩) (r.imp id (by simpa only [not_lt] using id))
        (fun _ a => a.2.2.2)
    · have empty : bundle loc (waitGroup G α D (p ∘ loc) b) v = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        exact fun _ h => e ((congrArg p h.1).symm.trans h.2.2.1)
      simp [empty]
  · intro v
    cases e : p v with
    | none =>
      have empty : bundle loc (highGroup G D (p ∘ loc) (b+c)) v = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro x a
        obtain ⟨β,k,_⟩ := a.2.2
        simp [Function.comp_apply,a.1,e] at k
      simp [empty]
    | some γ =>
      have r := room v
      rw [e,Room] at r
      apply thin_side (F := fun x => γ < G.r x (b+c)) bound (fun _ a => ⟨a.1,a.2.1⟩)
      · simpa only [not_lt] using r.2.imp_right And.right
      intro x a
      obtain ⟨β,k,l⟩ := a.2.2
      simp [Function.comp_apply,a.1,e] at k
      exact k.symm ▸ l
  · intro β v
    by_cases e : p v = some β
    · have r := room v
      rw [e,Room] at r
      apply thin_side (F := fun x => G.r x b < β) bound (fun _ a => ⟨a.1,a.2.1⟩)
      · simpa only [not_lt] using r.2.imp_right And.left
      exact fun _ a => a.2.2.2
    · have empty : bundle loc (lowGroup G β D (p ∘ loc) b) v = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        exact fun _ h => e ((congrArg p h.1).symm.trans h.2.2.1)
      simp [empty]

end Parity
