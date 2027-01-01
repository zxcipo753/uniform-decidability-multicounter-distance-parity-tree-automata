module
public import Parity.FullComparison

@[expose] public section
namespace Parity
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 32768

variable {S Q O R Z U V : Type} {k d e : ℕ}

def constantFrom (F : Tree S → ℕ → Prop) (C : Set (Tree S)) (n : ℕ) :=
  ∀ m ≥ n, ∀ t ∈ C, F t m ↔ F t n

theorem stable_member (P : Presentation S Q O R k d) (C : Set (Tree S)) (n : ℕ)
    (h : constantFrom (sublevel P) C n) {t : Tree S} (c : t ∈ C)
    (fin : ∃ i, sublevel P t i) : sublevel P t n := by
  obtain ⟨i,v⟩ := fin
  exact (h (max i n) (le_max_right i n) t c).mp (sublevel_mono P t (le_max_left i n) v)

variable [Fintype Q] [DecidableEq Q] [Fintype O] [DecidableEq O] [Nonempty O]
  [Fintype R] [DecidableEq R] [Nonempty R] [Fintype S]
  [Fintype Z] [DecidableEq Z] [Fintype U] [DecidableEq U] [Nonempty U]
  [Fintype V] [DecidableEq V] [Nonempty V]

theorem charge_stable (P : Presentation S Q O R k d) (C : Set (Tree S)) (n : ℕ)
    (h : constantFrom (sublevel P) C n) : Steady (chargeAut P).aut C n := by
  intro m le
  apply Set.Subset.antisymm
  · intro t v
    exact ⟨v.1,charge_lower P t n (stable_member P C n h v.1
      ⟨_,charge_upper P t m v.2⟩)⟩
  exact fun _ v => ⟨v.1,level_mono v.2 le⟩

variable [DecidableEq S]

def commonAut (P : Presentation S Q O R k d) (B : TreeAut S Z U V 0 e) :=
  limitAut (chargeAut P).aut B

def stableAtTest (P : Presentation S Q O R k d) (B : TreeAut S Z U V 0 e) (n : ℕ) :=
  includeLevel (exactLevel P n).aut (commonAut P B) n 0

theorem stable_at_test (P : Presentation S Q O R k d) (B : TreeAut S Z U V 0 e) (n : ℕ) :
    stableAtTest P B n = true ↔ constantFrom (sublevel P) (domain B) n := by
  rw [stableAtTest,include_level]
  simp only [exact_level,commonAut,limit_exact]
  constructor
  · intro h m le t c
    exact ⟨fun a => h t ⟨c,finite_env ⟨_,charge_lower P t m a⟩⟩,sublevel_mono P t le⟩
  rintro h t ⟨c,y⟩
  have atN := (cutoff_iff _ (domain_regular B) n).mp (charge_stable P _ n h) (show
    t ∈ domain B ∩ {v | Env (chargeAut P).aut v} from ⟨c,y⟩)
  exact stable_member P _ n h c ⟨_,charge_upper P t n atN⟩

theorem can_stabilize (P : Presentation S Q O R k d) (B : TreeAut S Z U V 0 e) :
    stabilizesTest (chargeAut P).aut B = true ↔ ∃ n, stableAtTest P B n = true := by
  rw [stabilized_test]
  constructor
  · rintro ⟨n,h⟩
    refine ⟨raisedCap P n,?_⟩
    rw [stableAtTest,include_level]
    rw [cutoffTest,include_level] at h
    exact fun t l => (exact_level P t _).mpr (charge_upper P t n (h t l))
  rintro ⟨n,h⟩
  exact ⟨n,(cutoff_test _ B n).mpr (charge_stable P _ _ ((stable_at_test P B n).mp h))⟩

def firstCutoff (P : Presentation S Q O R k d) (B : TreeAut S Z U V 0 e) :=
  minimumTest _ _ (can_stabilize P B)

theorem first_cutoff (P : Presentation S Q O R k d) (B : TreeAut S Z U V 0 e) :
    (firstCutoff P B = none ↔ ¬ ∃ n, constantFrom (sublevel P) (domain B) n) ∧
    ∀ n, firstCutoff P B = some n →
      IsLeast {j | constantFrom (sublevel P) (domain B) j} n ∧
      ∀ m ≥ n, ∀ t, (t ∈ domain B ∧ sublevel P t m ↔ D (commonAut P B) t 0) := by
  have ok := minimum_test (can_stabilize P B) (stable_at_test P B)
  refine ⟨ok.1,fun n eq => ⟨ok.2 _ eq,?_⟩⟩
  have stable : constantFrom (sublevel P) (domain B) n := (ok.2 _ eq).1
  have test := (stable_at_test P B n).mpr stable
  rw [stableAtTest,include_level] at test
  intro m le t
  constructor
  · rintro ⟨c,h⟩
    exact (limit_exact _ B t).mpr ⟨c,finite_env ⟨m,charge_lower P t m h⟩⟩
  intro h
  exact ⟨((limit_exact _ B t).mp h).1,sublevel_mono P t le ((exact_level P t n).mp (test t h))⟩

theorem no_first_cutoff (P : Presentation S Q O R k d) (B : TreeAut S Z U V 0 e)
    (h : firstCutoff P B = none) : leastCutoff (chargeAut P).aut B = none := by
  have denied : stabilizesTest (chargeAut P).aut B ≠ true := by
    intro yes
    obtain ⟨n,p⟩ := (can_stabilize P B).mp yes
    exact (first_cutoff P B).1.mp h ⟨n,(stable_at_test P B n).mp p⟩
  simp [leastCutoff,minimumTest,denied]

theorem finite_above [Encodable S] (P : Presentation S Q O R k d) (B : TreeAut S Z U V 0 e)
    (h : firstCutoff P B = none) (n : ℕ) :
    let bad : ¬ Steady (chargeAut P).aut (domain B) n :=
      fun c => (least_cutoff _ B).1.mp (no_first_cutoff P B h) ⟨n,c⟩
    let t := unfoldTree (aboveCutoff (chargeAut P).aut B n bad).2
    t ∈ domain B ∧ (∃ m, sublevel P t m) ∧ ¬ sublevel P t n := by
  obtain ⟨c,⟨m,v⟩,no⟩ := rejected_cutoff (chargeAut P).aut B (no_first_cutoff P B h) n
  exact ⟨c,⟨_,charge_upper P _ m v⟩,mt (charge_lower P _ n) no⟩

end Parity
