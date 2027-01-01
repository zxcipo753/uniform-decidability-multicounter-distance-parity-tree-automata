module
public import Parity.Presentations

@[expose] public section
namespace Parity
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 16384

variable {S Q O R Z U V : Type} {k d l e : ℕ}

def boundedPreorder (P : Presentation S Q O R k d) (G : Presentation S Z U V l e) :=
  ∀ L : Set (Tree S), (∃ m, ∀ t ∈ L, sublevel G t m) → ∃ n, ∀ t ∈ L, sublevel P t n

variable [Fintype Q] [DecidableEq Q] [Fintype O] [DecidableEq O] [Nonempty O]
  [Fintype R] [DecidableEq R] [Nonempty R] [Fintype S]
  [Fintype Z] [DecidableEq Z] [Fintype U] [DecidableEq U] [Nonempty U]
  [Fintype V] [DecidableEq V] [Nonempty V]

theorem charge_bounded (P : Presentation S Q O R k d) (L : Set (Tree S)) :
    (∃ n, ∀ t ∈ L, D (chargeAut P).aut t n) ↔ ∃ n, ∀ t ∈ L, sublevel P t n :=
  ⟨fun ⟨n,h⟩ => ⟨_,fun t l => charge_upper P t n (h t l)⟩,
   fun ⟨n,h⟩ => ⟨n,fun t l => charge_lower P t n (h t l)⟩⟩

variable [DecidableEq S]

def compareLevels (P : Presentation S Q O R k d) (G : Presentation S Z U V l e) :=
  dominatesTest (chargeAut P).aut (chargeAut G).aut

theorem compare_levels (P : Presentation S Q O R k d) (G : Presentation S Z U V l e) :
    compareLevels P G = true ↔ boundedPreorder P G := by
  rw [compareLevels,dominates_test]
  simp only [PreorderOnTrees,boundedPreorder,charge_bounded]

theorem compare_both (P : Presentation S Q O R k d) (G : Presentation S Z U V l e) :
    (compareLevels P G && compareLevels G P) = true ↔
      boundedPreorder P G ∧ boundedPreorder G P := by
  rw [Bool.and_eq_true,compare_levels,compare_levels]

def leftBudget (P : Presentation S Q O R k d) (G : Presentation S Z U V l e) (b : ℕ) :=
  raisedCap P (relativeCap (chargeAut P).aut (chargeAut G).aut b)

theorem left_budget (P : Presentation S Q O R k d) (G : Presentation S Z U V l e)
    (yes : compareLevels P G = true) (b : ℕ) :
    ∀ t, sublevel G t b → sublevel P t (leftBudget P G b) :=
  fun t h => charge_upper P t _
    (correction (chargeAut P).aut (chargeAut G).aut yes b t (charge_lower G t b h))

def rightBudget (P : Presentation S Q O R k d) (G : Presentation S Z U V l e) :=
  raisedCap G (separatingCap (chargeAut P).aut (chargeAut G).aut)

variable [Encodable S]

theorem regular_separator (P : Presentation S Q O R k d) (G : Presentation S Z U V l e)
    (no : compareLevels P G = false) (n : ℕ) :
    let t := unfoldTree (separateGraph (chargeAut P).aut (chargeAut G).aut
      (separation_failure _ _ no n)).2
    sublevel G t (rightBudget P G) ∧ ¬ sublevel P t n := by
  obtain ⟨h,a⟩ := separating_tree (chargeAut P).aut (chargeAut G).aut no n
  exact ⟨charge_upper G _ _ h,mt (charge_lower P _ _) a⟩

end Parity
