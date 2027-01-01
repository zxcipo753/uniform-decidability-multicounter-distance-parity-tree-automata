module
public import Parity.SignalInput
public import Parity.FixedCompiler

@[expose] public section
namespace Parity
set_option synthInstance.maxSize 8192
variable {A B Q C : Type} {r m : ℕ}
variable [Fintype Q] [DecidableEq Q] [Fintype C] [DecidableEq C]

-- Only the types of the memory and the emitted colours enter the size.
-- No enumeration of semantic predicates is required by the algorithm.
def strategySize (Q C : Type) [Fintype Q] [DecidableEq Q] [Fintype C] [DecidableEq C]
    (r m : ℕ) (G : Machine (A × B)) :=
  let D := readSignals Q C r m G
  Fintype.card ((InputState Q C r m × D.X) × Recent D.Y)

def classBudget (Q C : Type) [Fintype Q] [DecidableEq Q] [Fintype C] [DecidableEq C] (r : ℕ) :=
  Fintype.card (BitLetter Q C r)

def wordCutoff (Q C : Type) [Fintype Q] [DecidableEq Q] [Fintype C] [DecidableEq C]
    (r : ℕ) (G : Machine (A × B)) :=
  let t := classBudget Q C r
  derivedBound Q C r (strategySize Q C r t G) t

theorem budget_order (Q C : Type) [Fintype Q] [DecidableEq Q] [Fintype C] [DecidableEq C] (r : ℕ) :
    Nonempty (ClassList (Letter Q C r) (classBudget Q C r)) := by
  classical
  let _ := Fintype.ofFinite (Letter Q C r)
  let L := classListOf (Letter Q C r)
  have le : (allClasses (Letter Q C r)).card ≤ classBudget Q C r := by
    apply Finset.card_image_le.trans
    rw [Finset.card_univ,← Nat.card_eq_fintype_card,matrix_card]
    exact le_rfl
  exact ⟨L.rank,fun x => (L.bound x).trans_le le,L.same,L.later⟩

theorem reactive_congr {P R : (ℕ → A × B) → Prop} (eq : ∀ w, P w ↔ R w) :
    Reactive P ↔ Reactive R := Iff.of_eq (congrArg Reactive (funext fun w => propext (eq w)))

set_option maxHeartbeats 1500000 in
theorem strategy_bound [DecidableEq (Letter Q C r)] (L : ClassList (Letter Q C r) m)
    (p : Q) (letter : A × B → Letter Q C r) (G : Machine (A × B))
    (win : Reactive (SummaryGame L p letter (reads G))) :
    Reactive (Target p letter (reads G) (derivedBound Q C r (strategySize Q C r m G) m)) := by
  let M := summaryMachine L p letter G
  let D := compileGame M
  have hw : Reactive (reads M) := (reactive_congr (exact_machine L p letter G)).mpr win
  obtain ⟨u,hu⟩ := (plan_iff (compile_correct M)).mp hw
  let f := playStep D u.2.1
  have valid := fun a => (exact_machine L p letter G _).mp (winning_table (compile_correct M) hu a)
  have h := project_graph L D.init f u.2.1 valid
  refine ⟨fun l a => (u.2.1 (storeInput D.init f l) a).1,fun a => ?_⟩
  simp only [answer,history_scan]
  exact h a

theorem word_cutoff (p : Q) (letter : A × B → Letter Q C r) (G : Machine (A × B))
    (positive : ∀ a x y l, (letter a).edge x y l → 0 < l.1.val) :
    (∃ n, Reactive (Target p letter (reads G) n)) ↔
    Reactive (Target p letter (reads G) (wordCutoff Q C r G)) := by
  classical
  obtain ⟨L⟩ := budget_order Q C r
  exact ⟨fun ⟨_,h⟩ => strategy_bound L p letter G (lift_policy L positive h),fun h => ⟨_,h⟩⟩

end Parity
