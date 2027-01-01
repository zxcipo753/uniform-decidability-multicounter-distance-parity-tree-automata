module
public import Parity.Regions

@[expose] public section
namespace Parity
variable {X A R B : Type} {E : Arena X A R} {e w b c : ℕ}
  {G : Gauge X} {α : Rank} {D : X → Prop} {loc : X → List B} {f : X → Option Rank}
  {x y : X} {m : Option ℕ} {z : Lane α}

def HandOff (G : Gauge X) (D : X → Prop) (f : X → Option Rank)
    (e b c : ℕ) (z : Lane α) (y : X) (m : Option ℕ) :=
  (occupied G D f b c y z ∧ (laneTerms G D f e b c z).keep y m) ∨
    ∃ v, Earlier bandMajor bandMinor z v ∧ occupied G D f b c y v ∧
      (laneTerms G D f e b c v).start y

theorem lane_start (G : Gauge X) (e b c : ℕ) (dx : D x) (low : G.r x 0 < α)
    (valid : ∀ β, f x = some β → β < α) :
    ∃ z : Lane α, occupied G D f b c x z ∧ (laneTerms G D f e b c z).start x := by
  cases h : f x with
  | none =>
    have a : waitGroup G α D f b x := ⟨dx,h,(G.down x 0 b (Nat.zero_le _)).trans_lt low⟩
    exact ⟨.small,a,a,low⟩
  | some β =>
    by_cases le : G.r x (b+c) ≤ β
    · exact ⟨.later ⟨β,valid _ h⟩,⟨dx,h⟩,le⟩
    · have a : highGroup G D f (b+c) x := ⟨dx,β,h,lt_of_not_ge le⟩
      exact ⟨.above,a,a,low⟩

theorem band_limits (a : occupied G D f b c x z)
    (g : (laneTerms G D f e b c z).give y m) :
    G.r y (offset (b+c+c+c) m) < α ∧ (f x ≠ none → G.r y (b+c+c) < α) ∧
      (bandMajor z < α → f x = some (bandMajor z) ∧ G.r y (b+c) ≤ bandMajor z) := by
  have mono : ∀ i j, i ≤ j → G.r y (offset j m) ≤ G.r y (offset i m) := by
    intro i j h
    apply G.down
    unfold offset
    split <;> omega
  have le : ∀ i j, i ≤ j → G.r y j ≤ G.r y (offset i m) := by
    intro i j h
    apply G.down
    unfold offset
    split <;> omega
  cases z with
  | waiting =>
    exact ⟨g.1,fun h => (h a.2).elim,fun h => (lt_irrefl _ h).elim⟩
  | small | above =>
    exact ⟨(mono b _ (by omega)).trans_lt g,fun _ => (le b _ (by omega)).trans_lt g,
      fun h => (lt_irrefl _ h).elim⟩
  | primary β =>
    have t : G.r y (offset (b+c) m) ≤ β.val := g.1
    exact ⟨(mono _ _ (by omega)).trans_lt (t.trans_lt β.property),
      fun _ => (le _ _ (by omega)).trans_lt (t.trans_lt β.property),
      fun _ => ⟨a.2,(le _ _ le_rfl).trans t⟩⟩
  | later β =>
    have t : G.r y (offset (b+c+c) m) ≤ β.val := g.1
    exact ⟨(mono _ _ (by omega)).trans_lt (t.trans_lt β.property),
      fun _ => (le _ _ le_rfl).trans_lt (t.trans_lt β.property),fun h => (lt_irrefl _ h).elim⟩
  | below β =>
    have t : G.r y (offset b m) < β.val := g
    exact ⟨(mono _ _ (by omega)).trans_lt (t.trans β.property),
      fun _ => (le _ _ (by omega)).trans_lt (t.trans β.property),
      fun _ => ⟨a.2.1,(le _ _ (by omega)).trans t.le⟩⟩

theorem same_phase (a : occupied G D f b c x z)
    (g : (laneTerms G D f e b c z).give y m) (dy : D y) (same : f y = f x)
    (valid : ∀ β, f x = some β → β < α) :
    HandOff G D f e b c z y m := by
  have le : G.r y b ≤ G.r y (offset b m) := by
    apply G.down
    unfold offset
    split <;> omega
  cases z with
  | waiting =>
    by_cases k : m = some e
    · have low := g.2 k
      have t : waitGroup G α D f b y :=
        ⟨dy,same.trans a.2,(G.down _ _ _ (Nat.zero_le _)).trans_lt low⟩
      exact Or.inr ⟨.small,Or.inr ⟨rfl,by simp [bandMinor]⟩,t,t,low⟩
    · exact Or.inl ⟨⟨dy,same.trans a.2⟩,k⟩
  | small =>
    have t : waitGroup G α D f b y := ⟨dy,same.trans a.2.1,le.trans_lt g⟩
    exact Or.inl ⟨t,t⟩
  | primary β | later β =>
    by_cases k : m = some e
    · have low := g.2 k
      have t : lowGroup G β.val D f b y :=
        ⟨dy,same.trans a.2,(G.down _ _ _ (Nat.zero_le _)).trans_lt low⟩
      refine Or.inr ⟨.below β,?_,t,t,low⟩
      first | exact Or.inr ⟨rfl,by simp [bandMinor]⟩ | exact Or.inl β.property
    · exact Or.inl ⟨⟨dy,same.trans a.2⟩,k⟩
  | below β =>
    have t : lowGroup G β.val D f b y := ⟨dy,same.trans a.2.1,le.trans_lt g⟩
    exact Or.inl ⟨t,t⟩
  | above =>
    obtain ⟨_,β,h,_⟩ := a
    by_cases k : G.r y (b+c) ≤ β
    · exact Or.inr ⟨.later ⟨β,valid _ h⟩,Or.inr ⟨rfl,by simp [bandMinor]⟩,⟨dy,same.trans h⟩,k⟩
    · have t : highGroup G D f (b+c) y := ⟨dy,β,same.trans h,lt_of_not_ge k⟩
      exact Or.inl ⟨t,t⟩

theorem boundary {U : Set X} (a : occupied G D f b c x z)
    (g : (laneTerms G D f e b c z).give y m) (dy : D y) (mem : y ∈ U)
    (valid : ∀ u β, f u = some β → β < α)
    (chg : Change G U b (b+c) (f x) (f y)) :
    HandOff G D f e b c z y m := by
  have lim := band_limits a g
  generalize hx : f x = old at chg
  generalize hy : f y = new at chg
  cases chg with
  | same => exact same_phase a g dy (hy.trans hx.symm) (valid x)
  | activate old β cover decrease =>
    have l := valid _ _ hy
    refine Or.inr ⟨.primary ⟨β,l⟩,Or.inl ?_,⟨dy,hy⟩,cover _ mem⟩
    by_cases lt : bandMajor z < α
    · obtain ⟨eq,le⟩ := lim.2.2 lt
      exact (decrease _ (hx.symm.trans eq)).resolve_right (fun h => (h y mem).not_ge le)
    · exact l.trans_le (le_of_not_gt lt)
  | finish γ high =>
    have l : ¬ bandMajor z < α := by
      intro lt
      obtain ⟨eq,le⟩ := lim.2.2 lt
      rw [Option.some.inj (eq.symm.trans hx)] at le
      exact (high _ mem).not_ge le
    have later : bandMajor z = α ∧ 2 < bandMinor z := by
      cases z with
      | primary β | below β => exact (l β.property).elim
      | waiting => cases a.2.symm.trans hx
      | small => cases a.2.1.symm.trans hx
      | later | above => exact ⟨rfl,by simp [bandMinor]⟩
    exact Or.inr ⟨.waiting,Or.inr ⟨later.1.symm,later.2⟩,⟨dy,hy⟩,lim.2.1 (by simp [hx])⟩

end Parity
