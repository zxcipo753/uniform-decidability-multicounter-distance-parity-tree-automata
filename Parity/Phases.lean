module
public import Parity.Assembly

@[expose] public section
namespace Parity
open scoped Classical

variable {X A R B : Type} {E : Arena X A R} {e N w : ℕ}

def ChildTree (E : Arena X A R) (loc : X → List B) :=
  ∀ x u r y, E.offer x u → E.dest x u r = some y → ∃ a, loc y = a :: loc x

def bundle (loc : X → List B) (D : X → Prop) (v : List B) : Set X :=
  {x | loc x = v ∧ D x}

def Narrow (loc : X → List B) (D : X → Prop) (w : ℕ) :=
  ∀ v, (bundle loc D v).Finite ∧ (bundle loc D v).ncard ≤ w

-- All thresholds in a width induction are bounded by α. Truncate missing
-- ranks to α itself. Only strict comparisons are made at that threshold.
structure Gauge (X : Type) where
  r : X → ℕ → Rank
  α : Rank
  down : ∀ x i j, i ≤ j → r x j ≤ r x i

def Represents (G : Gauge X) (E : Arena X A R) (N e : ℕ) :=
  (∀ x a θ, θ ≤ G.α → (Under E N e true θ x a ↔ G.r x a < θ)) ∧
  (∀ x a θ, θ < G.α → (Under E N e false θ x a ↔ G.r x a ≤ θ)) ∧
  ∀ x, Defender E N x (fresh 0) → G.r x 0 < G.α

theorem gauge_exists (top : TopEven E e) (N : ℕ) : ∃ G, Represents G E N e := by
  have chooseRank : ∀ z : X × ℕ, ∃ γ : Rank,
      Defender E N z.1 (fresh z.2) → ∀ s θ, Under E N e s θ z.1 z.2 ↔ test s θ γ := by
    intro z
    by_cases h : Defender E N z.1 (fresh z.2)
    · obtain ⟨γ,u⟩ := minimum_height top h
      exact ⟨γ,fun _ => u⟩
    · exact ⟨0,fun g => (h g).elim⟩
  choose f hf using chooseRank
  let α := ⨆ z, f z + 1
  have lt : ∀ z, f z < α := Ordinal.lt_iSup_add_one f
  let r := fun x a => if Defender E N x (fresh a) then f (x,a) else α
  have atMost : ∀ x a, r x a ≤ α := by
    intro x a
    unfold r
    split
    · exact (lt _).le
    · exact le_rfl
  have actual : ∀ x a s θ, Under E N e s θ x a → test s θ (r x a) := by
    intro x a s θ u
    have win : Defender E N x (fresh a) := by
      obtain ⟨I,T,V,_,i,h,_,v,_⟩ := u
      exact ⟨I,T,V,i,h,v⟩
    unfold r
    rw [ite_eq_left win]
    exact (hf (x,a) win _ _).mp u
  have attain : ∀ x a s θ, r x a < α → test s θ (r x a) → Under E N e s θ x a := by
    intro x a s θ
    unfold r
    split
    · rename_i h; exact fun _ => (hf (x,a) h _ _).mpr
    · exact fun g => (lt_irrefl _ g).elim
  have mono : ∀ x i j, i ≤ j → r x j ≤ r x i := by
    intro x i j le
    rcases (atMost x i).eq_or_lt with eq|l
    · exact (atMost x j).trans eq.ge
    exact actual _ _ false _ (cut_mono (attain x i false _ l (le_refl (r x i))) le)
  refine ⟨⟨r,α,mono⟩,fun x a θ le => ⟨actual x a true θ,fun h =>
    attain x a true θ (lt_of_lt_of_le h le) h⟩,fun x a θ l =>
      ⟨actual x a false θ,fun h => attain x a false θ (lt_of_le_of_lt h l) h⟩,?_⟩
  intro x h
  change r x 0 < α
  simpa [r,h] using lt (x,0)

variable {D : X → Prop} {loc : X → List B}

theorem thin_side {v : List B} {F : X → Prop} {U : Set X}
    (bound : Narrow loc D (w+1)) (sub : U ⊆ bundle loc D v)
    (miss : ¬ (bundle loc D v).ncard = w+1 ∨ ∃ x ∈ bundle loc D v, ¬ F x)
    (incl : ∀ x ∈ U, F x) : U.Finite ∧ U.ncard ≤ w := by
  obtain ⟨fin,cap⟩ := bound v
  refine ⟨fin.subset sub,?_⟩
  rcases miss with ne|⟨x,m,no⟩
  · have := Set.ncard_le_ncard sub fin
    omega
  · have := Set.ncard_lt_ncard (s := U) (t := bundle loc D v)
      ⟨sub,fun h => no (incl _ (h m))⟩ fin
    omega

-- At a full bundle, a maximum taken at the lower offset covers all
-- requests. It is attained, so the strictly smaller part loses a slot.
def Room (G : Gauge X) (U : Set X) (w b h : ℕ) (α : Rank) : Option Rank → Prop
  | none => U.ncard ≠ w+1 ∨ ∃ x ∈ U, α ≤ G.r x b
  | some β => β < α ∧ (U.ncard ≠ w+1 ∨
      (∃ x ∈ U, β ≤ G.r x b) ∧ ∃ x ∈ U, G.r x h ≤ β)

inductive Change (G : Gauge X) (U : Set X) (b h : ℕ) :
    Option Rank → Option Rank → Prop
  | same (old) : Change G U b h old old
  | activate (old β) (cover : ∀ x ∈ U, G.r x b ≤ β)
      (decrease : ∀ γ, old = some γ → β < γ ∨ ∀ x ∈ U, γ < G.r x h) :
      Change G U b h old (some β)
  | finish (γ) (high : ∀ x ∈ U, γ < G.r x h) : Change G U b h (some γ) none

theorem phase_choice (G : Gauge X) {b h : ℕ} (bh : b ≤ h) (α : Rank)
    (U : Set X) (fin : U.Finite) (w : ℕ) (old : Option Rank)
    (previous : ∀ γ, old = some γ → γ < α) :
    ∃ new, Room G U w b h α new ∧ Change G U b h old new := by
  by_cases full : U.ncard = w+1
  case neg =>
    refine ⟨old,?_,.same old⟩
    cases old with
    | none => exact Or.inl full
    | some γ => exact ⟨previous γ rfl,Or.inl full⟩
  have ne : U.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h,Set.ncard_empty] at full
    omega
  obtain ⟨x,hx,mx⟩ := Set.Finite.exists_maximalFor (fun x => G.r x b) U fin ne
  let β := G.r x b
  have cover : ∀ y ∈ U, G.r y b ≤ β := by
    intro y hy
    exact le_of_not_gt fun l => l.not_ge (mx hy l.le)
  have start : β < α → Room G U w b h α (some β) :=
    fun l => ⟨l,Or.inr ⟨⟨x,hx,le_rfl⟩,x,hx,G.down x _ _ bh⟩⟩
  have wait : ¬ β < α → Room G U w b h α none :=
    fun l => Or.inr ⟨x,hx,le_of_not_gt l⟩
  cases old with
  | none =>
    by_cases l : β < α
    · exact ⟨_,start l,.activate _ _ cover (by simp)⟩
    · exact ⟨_,wait l,.same _⟩
  | some γ =>
    have lt := previous γ rfl
    by_cases l : β < γ
    · exact ⟨_,start (l.trans lt),.activate _ _ cover (by simp [l])⟩
    by_cases low : ∃ y ∈ U, G.r y h ≤ γ
    · exact ⟨some γ,⟨lt,Or.inr ⟨⟨x,hx,le_of_not_gt l⟩,low⟩⟩,.same _⟩
    have high : ∀ y ∈ U, γ < G.r y h := fun y hy =>
      lt_of_not_ge (fun h => low ⟨y,hy,h⟩)
    by_cases k : β < α
    · exact ⟨_,start k,.activate _ _ cover (by simp; exact Or.inr high)⟩
    · exact ⟨_,wait k,.finish _ high⟩

theorem phases (G : Gauge X) {b h : ℕ} (bh : b ≤ h) (α : Rank)
    (bound : Narrow loc D (w+1)) :
    ∃ f : List B → Option Rank,
      (∀ v, Room G (bundle loc D v) w b h α (f v)) ∧
      ∀ v a, Change G (bundle loc D (a :: v)) b h (f v) (f (a :: v)) := by
  let Y := {o : Option Rank // ∀ γ, o = some γ → γ < α}
  have chooseNext : ∀ v (o : Y), ∃ p : Y,
      Room G (bundle loc D v) w b h α p.val ∧ Change G (bundle loc D v) b h o.val p.val := by
    intro v o
    obtain ⟨p,r,c⟩ := phase_choice G bh α _ (bound v).1 w o.val o.property
    refine ⟨⟨p,?_⟩,r,c⟩
    rintro γ rfl
    exact r.1
  choose step ok using chooseNext
  let root : Y := ⟨none,by simp⟩
  let f := fun v => List.rec (motive := fun _ : List B => Y) (step [] root)
    (fun a v p => step (a :: v) p) v
  refine ⟨fun v => (f v).val,?_,fun v a => (ok _ (f v)).2⟩
  rintro (_|⟨a,v⟩)
  · exact (ok _ root).1
  · exact (ok _ (f v)).1

end Parity
