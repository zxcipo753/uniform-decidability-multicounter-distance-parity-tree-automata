module
public import Parity.ParityLanguage

@[expose] public section
namespace Parity
open scoped Classical
variable {M : Type} [Monoid M]

-- beginHere records an empty initial segment of the queues. The flag
-- boundary records that the preceding round ended with an arrival.
structure FactorInput (M : Type) where
  beginHere : Prop
  boundary : Prop
  openStage : Prop
  prefixValue : M
  factor : M

def intervalProd (w : ℕ → FactorInput M) (a : ℕ) : ℕ → M
  | 0 => 1
  | t+1 => if a ≤ t then intervalProd w a t * (w t).factor else 1

theorem interval_self (w : ℕ → FactorInput M) (a : ℕ) : intervalProd w a a = 1 := by
  cases a <;> simp [intervalProd]

def Pieces (test : Bool → M → Prop) (w : ℕ → FactorInput M) :=
  ∃ (b : ℕ) (f : ℕ → ℕ), (w b).beginHere ∧ (∀ i ≥ b, (w i).openStage) ∧
    StrictMono f ∧ b ≤ f 0 ∧ (b = f 0 ∨ (w (f 0)).boundary) ∧
    test false ((w b).prefixValue * intervalProd w b (f 0)) ∧
    ∀ j, (w (f (j+1))).boundary ∧ test true (intervalProd w (f j) (f (j+1)))

noncomputable def updateFactor (x : Bool × M) (v : M) (cut : Prop) : Bool × M :=
  if cut then (true,v) else (x.1,x.2*v)

def PartitionRun (test : Bool → M → Prop) (w : ℕ → FactorInput M) :=
  ∃ (b : ℕ) (s : ℕ → Bool × M) (cut : ℕ → Prop), (w b).beginHere ∧
    s b = (false,(w b).prefixValue) ∧ Often cut ∧
    ∀ i ≥ b, (w i).openStage ∧ s (i+1) = updateFactor (s i) (w i).factor (cut i) ∧
      (cut i → (b = i ∨ (w i).boundary) ∧ test (s i).1 (s i).2)

variable {test : Bool → M → Prop} {w : ℕ → FactorInput M}

theorem record_cuts {cut : ℕ → Prop} (hits : Often cut) (b : ℕ) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ b ≤ f 0 ∧ (∀ j, cut (f j)) ∧
      (∀ i, b ≤ i → i < f 0 → ¬ cut i) ∧ ∀ j i, f j < i → i < f (j+1) → ¬ cut i := by
  let next := fun k => Nat.find (hits k)
  let f := fun i => Nat.rec (motive := fun _ => ℕ) (next b) (fun _ l => next (l+1)) i
  refine ⟨f,strictMono_nat_of_lt_succ (fun j => (Nat.find_spec (hits (f j+1))).1),
    (Nat.find_spec (hits b)).1,?_,fun i l u h => Nat.find_min (hits b) u ⟨l,h⟩,
    fun j i l u h => Nat.find_min (hits (f j+1)) u ⟨l,h⟩⟩
  rintro (_|j)
  · exact (Nat.find_spec (hits b)).2
  · exact (Nat.find_spec (hits (f j+1))).2

theorem factor_intervals {b : ℕ} {s : ℕ → Bool × M} {cut : ℕ → Prop}
    (init : s b = (false,(w b).prefixValue))
    (step : ∀ i ≥ b, s (i+1) = updateFactor (s i) (w i).factor (cut i)) :
    (∀ j ≥ b, (∀ i, b ≤ i → i < j → ¬ cut i) →
      s j = (false,(w b).prefixValue * intervalProd w b j)) ∧
    ∀ a ≥ b, cut a → ∀ j > a, (∀ i, a < i → i < j → ¬ cut i) →
      s j = (true,intervalProd w a j) := by
  constructor
  · intro j le
    induction j,le using Nat.le_induction with
    | base => simp [init,interval_self]
    | succ j l ih =>
      intro no
      rw [step _ l,updateFactor,ite_eq_right (no j l (by omega)),intervalProd,
        ite_eq_left l,ih (fun i lo hi => no i lo (by omega))]
      simp [mul_assoc]
  · intro a l yes j lt
    induction j,lt using Nat.le_induction with
    | base => simp [step _ l,updateFactor,yes,intervalProd,interval_self]
    | succ j u ih =>
      intro no
      rw [step _ (by omega),updateFactor,ite_eq_right (no _ u (by omega)),
        intervalProd,ite_eq_left (show a ≤ j by omega),ih (fun i lo hi => no i lo (by omega))]

theorem pieces_iff : PartitionRun test w ↔ Pieces test w := by
  constructor
  · rintro ⟨b,s,cut,start,init,hits,step⟩
    obtain ⟨f,mono,lo,all,first,rest⟩ := record_cuts hits b
    obtain ⟨prefixes,groups⟩ := factor_intervals init (fun i l => (step i l).2.1)
    have head := (step _ lo).2.2 (all 0)
    rw [prefixes _ lo first] at head
    refine ⟨b,f,start,fun i l => (step _ l).1,mono,lo,head.1,head.2,?_⟩
    intro j
    have l := lo.trans (mono.monotone (Nat.zero_le j))
    have k := mono (Nat.lt_succ_self j)
    have post := (step _ (l.trans k.le)).2.2 (all (j+1))
    rw [groups _ l (all j) _ k (rest j)] at post
    exact ⟨post.1.resolve_left (by omega),post.2⟩
  · rintro ⟨b,f,start,openS,mono,lo,first,head,groups⟩
    let cut := fun i => ∃ j, i = f j
    let s := fun i => Nat.rec (motive := fun _ => Bool × M) (false,(w b).prefixValue)
      (fun a z => updateFactor z (w (b+a)).factor (cut (b+a))) (i-b)
    have init : s b = (false,(w b).prefixValue) := by unfold s; rw [Nat.sub_self]; rfl
    have step : ∀ i ≥ b, s (i+1) = updateFactor (s i) (w i).factor (cut i) := by
      intro i l
      conv => lhs; unfold s; rw [show i+1-b = (i-b)+1 by omega]
      change updateFactor (s i) (w (b+(i-b))).factor (cut (b+(i-b))) = _
      rw [Nat.add_sub_of_le l]
    obtain ⟨p,g⟩ := factor_intervals init step
    refine ⟨b,s,cut,start,init,fun a => ⟨f a,mono.id_le _,a,rfl⟩,fun i l =>
      ⟨openS _ l,step _ l,?_⟩⟩
    rintro ⟨j,rfl⟩
    cases j with
    | zero =>
      rw [p _ lo (by rintro _ _ lt ⟨j,rfl⟩; exact lt.not_ge (mono.monotone (Nat.zero_le j)))]
      exact ⟨first,head⟩
    | succ j =>
      have before := lo.trans (mono.monotone (Nat.zero_le j))
      have clear : ∀ i, f j < i → i < f (j+1) → ¬ cut i := by
        rintro _ u v ⟨z,rfl⟩
        have := mono.lt_iff_lt.mp u
        have := mono.lt_iff_lt.mp v
        omega
      rw [g _ before ⟨j,rfl⟩ _ (mono (Nat.lt_succ_self j)) clear]
      exact ⟨Or.inr (groups j).1,(groups j).2⟩

end Parity
