module
public import Parity.Reactive

@[expose] public section
namespace Parity
open scoped Classical
variable {Q C A B : Type} {m r : ℕ}
  {L : ClassList (Letter Q C r) m} [DecidableEq (Letter Q C r)]

def rowLegal (L : ClassList (Letter Q C r) m) (s : Device (Letter Q C r) m)
    (a : ChoiceRow (Letter Q C r) m) :=
  (∀ i j : Fin m, j.val = i.val + 1 → i.val < a.1.val →
    menu L (stableNumber L) (sharp good) i.val (addTo s a i) (some (a.2 j))) ∧
  menu L (stableNumber L) (sharp good) a.1.val (addTo s a a.1) none

def validRows (L : ClassList (Letter Q C r) m) (w : ℕ → ChoiceRow (Letter Q C r) m) :=
  ∀ i, rowLegal L (deviceAt w i) (w i)

theorem row_exact {P : ℕ → Buffers (Letter Q C r)} {U : ℕ → ℕ → Block (Letter Q C r)}
    {w : ℕ → ChoiceRow (Letter Q C r) m} (h : Records P U w) :
    validRows L w ↔ LegalQueues L P U (depthAt w) := by
  have eq : ∀ t (i : Fin m), addTo (deviceAt w t) (w t) i =
      testsFor (summaries (P t i.val ++ [U t i.val])) := by
    intro t i
    simp only [addTo,matching_device h,snapshotAt,append_tests,summaries,List.map_append,
      List.map_cons,List.map_nil,h.2]
  constructor
  · intro ok
    refine ⟨h.1,fun t i l => ?_,fun t => ?_⟩
    · have le : i + 1 < m := lt_of_le_of_lt l (w t).1.isLt
      have g := (ok t).1 ⟨i,by omega⟩ ⟨i+1,le⟩ rfl l
      rw [eq,← h.2] at g
      exact g
    · have g := (ok t).2
      rw [eq] at g
      exact g
  · intro ok t
    constructor
    · intro i j e l
      rw [eq,← h.2,e]
      exact ok.2.1 t i.val l
    · rw [eq]
      exact ok.2.2 t

theorem valid_test [Finite (Letter Q C r)] (L : ClassList (Letter Q C r) m) :
    WordTest (validRows L) := by
  let _ := finite_device (M := Letter Q C r) m
  let _ := Fintype.ofFinite (Device (Letter Q C r) m)
  exact test_preimage (fun _ => testsFor []) advanceDevice (fun s a => (s,a))
    (always_test (fun z => rowLegal L z.1 z.2))

abbrev Augment (A B M : Type) (m : ℕ) := A × B × ChoiceRow M m

def original {M : Type} (v : Augment A B M m) := (v.1,v.2.1)

def SummaryGame (L : ClassList (Letter Q C r) m) (p : Q)
    (letter : A × B → Letter Q C r) (T : (ℕ → A × B) → Prop)
    (v : ℕ → Augment A B (Letter Q C r) m) :=
  let w := fun i => (v i).2.2
  (∀ t (j : Fin m), j.val = 0 → (w t).2 j = letter (original (v t))) ∧ validRows L w ∧
  StageFair (depthAt w) (stableNumber L) m ∧
  (T (original ∘ v) → reportCut p (stableNumber L)
    (transmit (fun _ => testsFor []) advanceDevice reportOf w))

variable [Fintype Q] [Fintype C]

theorem summary_test (L : ClassList (Letter Q C r) m) (p : Q)
    (letter : A × B → Letter Q C r) {T : (ℕ → A × B) → Prop} (test : WordTest T) :
    WordTest (SummaryGame L p letter T) := by
  let _ : Finite (Letter Q C r) := Finite.of_equiv _ (bitEquiv Q (Label C r))
  let _ := finite_device (M := Letter Q C r) m
  let _ := Fintype.ofFinite (Device (Letter Q C r) m)
  let rows := fun z : Augment A B (Letter Q C r) m => z.2.2
  exact test_pair (always_test (fun v => ∀ j : Fin m, j.val = 0 →
    (rows v).2 j = letter (original v)))
    (test_pair (test_map rows (valid_test L))
      (test_pair (test_map rows (test_preimage (fun _ => testsFor []) advanceDevice reportOf
        (report_fair_test (stableNumber L) (Letter Q C r) m)))
        (test_pair (test_map original test) (test_map rows (test_preimage (fun _ => testsFor [])
          advanceDevice reportOf (report_cut_test p (stableNumber L) r m))) (fun g a => g → a))
        And)
      And)
    And

end Parity
