module
public import Parity.Infinite

@[expose] public section
namespace Parity

-- A finite tree of choices within one public round. True is the designated
-- player. Each internal vertex has its own index, even on unused branches.
inductive Turn (Z : Type) where
  | done : Z → Turn Z
  | ask : Bool → Turn Z → Turn Z → Turn Z

variable {Z : Type} {N : ℕ}

def span : Turn Z → ℕ
  | .done _ => 0
  | .ask _ l r => span l + span r + 1

def forceTurn (side : Bool) (u : Z → Prop) : Turn Z → Prop
  | .done z => u z
  | .ask s l r => if s = side then forceTurn side u l ∨ forceTurn side u r
      else forceTurn side u l ∧ forceTurn side u r

def turnResult (f : Bool → ℕ → Bool) (i : ℕ) : Turn Z → Z
  | .done z => z
  | .ask s l r => if f s i then turnResult f (i+1) l else turnResult f (i+1+span l) r

theorem force_complement (t : Turn Z) (u : Z → Prop) :
    forceTurn false (fun z => ¬ u z) t ↔ ¬ forceTurn true u t := by
  induction t with
  | done => rfl
  | ask s l r a b =>
    cases s <;> simp only [forceTurn,a,b,Bool.false_eq_true,Bool.true_eq_false,↓reduceIte]
    · exact ⟨fun h g => h.elim (fun e => e g.1) (fun e => e g.2),
        fun h => or_iff_not_imp_left.mpr (fun i j => h ⟨not_not.mp i,j⟩)⟩
    · exact not_or.symm

theorem force_plan (s : Bool) (u : Z → Prop) (t : Turn Z) (i : ℕ)
    (h : forceTurn s u t) :
    ∃ a : ℕ → Bool, ∀ f : Bool → ℕ → Bool,
      (∀ j, i ≤ j → j < i + span t → f s j = a j) → u (turnResult f i t) := by
  induction t generalizing i with
  | done => exact ⟨fun _ => false,fun _ _ => h⟩
  | ask b l r left right =>
    rw [forceTurn] at h
    by_cases eq : b = s
    · subst b
      rw [ite_eq_left rfl] at h
      rcases h with h | h
      · obtain ⟨a,good⟩ := left (i+1) h
        refine ⟨fun j => if j = i then true else a j,fun f same => ?_⟩
        simp only [span] at same
        rw [turnResult,same i le_rfl (by omega),ite_eq_left rfl,ite_eq_left rfl]
        exact good _ (fun j lo hi => (same j (by omega) (by omega)).trans
          (ite_eq_right (by omega)))
      · obtain ⟨a,good⟩ := right (i+1+span l) h
        refine ⟨fun j => if j = i then false else a j,fun f same => ?_⟩
        simp only [span] at same
        rw [turnResult,same i le_rfl (by omega),ite_eq_left rfl,ite_eq_right Bool.false_ne_true]
        exact good _ (fun j lo hi => (same j (by omega) (by omega)).trans
          (ite_eq_right (by omega)))
    rw [ite_eq_right eq] at h
    obtain ⟨a,ha⟩ := left (i+1) h.1
    obtain ⟨c,hc⟩ := right (i+1+span l) h.2
    refine ⟨fun j => if j < i+1+span l then a j else c j,fun f same => ?_⟩
    simp only [span] at same
    rw [turnResult]
    split
    · exact ha _ (fun j lo hi => (same j (by omega) (by omega)).trans (ite_eq_left hi))
    · exact hc _ (fun j lo hi => (same j (by omega) (by omega)).trans
        (ite_eq_right (Nat.not_lt.mpr lo)))

abbrev TurnPlan (N : ℕ) := Fin N → Bool

def playTurn (t : Turn Z) (a b : TurnPlan N) : Z :=
  turnResult (fun s i => if h : i < N then (if s then a else b) ⟨i,h⟩ else false) 0 t

theorem turn_minimax (t : Turn Z) (u : Z → Prop) (bd : span t ≤ N) :
    (forceTurn true u t ↔ ∃ a : TurnPlan N, ∀ b, u (playTurn t a b)) ∧
    (forceTurn true u t ↔ ∀ b : TurnPlan N, ∃ a, u (playTurn t a b)) := by
  have fwd : forceTurn true u t → ∃ a : TurnPlan N, ∀ b, u (playTurn t a b) := by
    intro h
    obtain ⟨a,ha⟩ := force_plan true u t 0 h
    refine ⟨fun i => a i.val,fun b => ha _ ?_⟩
    intro j _ lt
    simp only [dite_eq_left (show j < N by omega),↓reduceIte]
  have mid : (∃ a : TurnPlan N, ∀ b, u (playTurn t a b)) →
      ∀ b : TurnPlan N, ∃ a, u (playTurn t a b) := fun ⟨a,h⟩ b => ⟨a,h b⟩
  have back : (∀ b : TurnPlan N, ∃ a, u (playTurn t a b)) → forceTurn true u t := by
    intro v
    by_contra bad
    obtain ⟨b,hb⟩ := force_plan false _ t 0 ((force_complement t u).mpr bad)
    obtain ⟨a,h⟩ := v (fun i => b i.val)
    apply absurd h
    unfold playTurn
    apply hb
    intro j _ lt
    simp only [dite_eq_left (show j < N by omega),Bool.false_eq_true,↓reduceIte]
  exact ⟨⟨fwd,back ∘ mid⟩,⟨mid ∘ fwd,back⟩⟩

end Parity
