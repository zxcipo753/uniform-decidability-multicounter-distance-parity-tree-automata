module
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section
namespace Parity

def passesStage (P : ℕ → ℕ → Bool) (s u : ℕ) :=
  u = s+1 ∨ (u ≤ s ∧ ∀ v : Fin (s+1), P u v.val = true)

instance (P : ℕ → ℕ → Bool) (s u : ℕ) : Decidable (passesStage P s u) := by
  unfold passesStage
  infer_instance

def stageCandidate (P : ℕ → ℕ → Bool) (s : ℕ) :=
  Nat.find (show ∃ u, passesStage P s u from ⟨s+1,.inl rfl⟩)

def signalChange (P : ℕ → ℕ → Bool) (s : ℕ) :=
  decide (stageCandidate P s ≠ stageCandidate P (s+1))

theorem stage_spec (P : ℕ → ℕ → Bool) (s : ℕ) :
    IsLeast {u | passesStage P s u} (stageCandidate P s) := by
  unfold stageCandidate
  exact ⟨Nat.find_spec _,fun _ h => Nat.find_min' _ h⟩

theorem stage_mono (P : ℕ → ℕ → Bool) (s : ℕ) :
    stageCandidate P s ≤ stageCandidate P (s+1) := by
  have bound : stageCandidate P s ≤ s+1 := (stage_spec P s).2 (show passesStage P s (s+1) from .inl rfl)
  by_cases h : stageCandidate P (s+1) ≤ s
  · have ok : passesStage P (s+1) (stageCandidate P (s+1)) := (stage_spec P (s+1)).1
    rcases ok with eq | ⟨_,all⟩
    · omega
    exact (stage_spec P s).2 (show passesStage P s _ from
      .inr ⟨h,fun v => all v.castSucc⟩)
  omega

theorem finite_signals (P : ℕ → ℕ → Bool) :
    (∃ u, ∀ v, P u v = true) ↔ ∃ a, ∀ s ≥ a, signalChange P s = false := by
  classical
  constructor
  · rintro ⟨u,h⟩
    have bd : ∃ b, ∀ s, stageCandidate P s ≤ b := by
      refine ⟨u,fun s => ?_⟩
      by_cases le : u ≤ s
      · exact (stage_spec P s).2 (show passesStage P s u from .inr ⟨le,fun v => h v.val⟩)
      exact le_trans ((stage_spec P s).2 (show passesStage P s (s+1) from .inl rfl))
        (by omega)
    let b := Nat.find bd
    have hb : ∀ s, stageCandidate P s ≤ b := Nat.find_spec bd
    have att : ∃ a, stageCandidate P a = b := by
      by_contra h'
      have low : ∀ s, stageCandidate P s ≤ b-1 := by
        intro s
        have ne : stageCandidate P s ≠ b := fun eq => h' ⟨s,eq⟩
        have := hb s
        omega
      have l : b ≤ b-1 := Nat.find_min' bd low
      have ne : stageCandidate P 0 ≠ b := fun eq => h' ⟨0,eq⟩
      have := hb 0
      omega
    obtain ⟨a,e⟩ := att
    refine ⟨a,fun s hs => ?_⟩
    have lo := monotone_nat_of_le_succ (stage_mono P) hs
    have eq := le_antisymm (stage_mono P s) ((hb (s+1)).trans (e ▸ lo : b ≤ stageCandidate P s))
    simp [signalChange,eq]
  rintro ⟨a,h⟩
  have stable : ∀ s ≥ a, stageCandidate P s = stageCandidate P a := by
    intro s l
    induction s, l using Nat.le_induction with
    | base => rfl
    | succ s l ih =>
      have eq := h s l
      simp only [signalChange,decide_eq_false_iff_not,not_not] at eq
      exact eq.symm.trans ih
  refine ⟨stageCandidate P a,fun v => ?_⟩
  let s := max (max a v) (stageCandidate P a)
  have sa : a ≤ s := by unfold s; omega
  have sv : v ≤ s := by unfold s; omega
  have su : stageCandidate P a ≤ s := le_max_right _ _
  have ok : passesStage P s (stageCandidate P s) := (stage_spec P s).1
  rw [stable s sa] at ok
  rcases ok with eq | ⟨_,all⟩
  · omega
  exact all ⟨v,by omega⟩

end Parity
