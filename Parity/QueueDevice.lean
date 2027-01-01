module
public import Parity.CutDetector

@[expose] public section
namespace Parity
open scoped Classical
abbrev ChoiceRow (M : Type) (m : ℕ) := Fin m × (Fin m → M)
abbrev Device (M : Type) (m : ℕ) := Fin m → Snapshot M

variable {M : Type} {m : ℕ} {P : ℕ → Buffers M} {U : ℕ → ℕ → Block M}
  {w : ℕ → ChoiceRow M m}

def depthAt (w : ℕ → ChoiceRow M m) (t : ℕ) := (w t).1.val

def Records (P : ℕ → Buffers M) (U : ℕ → ℕ → Block M) (w : ℕ → ChoiceRow M m) :=
  Timeline P U (depthAt w) m ∧ ∀ t (i : Fin m), (U t i.val).1 = (w t).2 i

-- Actual block data are reconstructed for the proof, using only the
-- publicly chosen depth and incoming matrices. They are never transmitted.
theorem restore (w : ℕ → ChoiceRow M m) (a : ℕ → M) :
    ∃ P U, Records P U w ∧ ∀ t, (U t 0).2 = [a t] := by
  let block := fun t (B : Buffers M) i =>
    ((w t).2 ⟨i % m,Nat.mod_lt _ (Nat.zero_lt_of_lt (w t).1.isLt)⟩,pending B i ++ [a t])
  let update := fun t (B : Buffers M) i => if i < depthAt w t then []
    else if i = depthAt w t then B i ++ [block t B i] else B i
  let P := fun i => Nat.rec (motive := fun _ => Buffers M) (fun _ => []) update i
  let U := fun i => block i (P i)
  refine ⟨P,U,⟨⟨fun _ => rfl,fun t => ⟨(w t).1.isLt,?_⟩⟩,?_⟩,fun _ => rfl⟩
  · change Cascade (P t) (update t (P t)) (U t) _
    refine ⟨fun i l => ⟨by simp [update,l],?_⟩,by simp [update,U],?_⟩
    · simp [U,block,pending,dataOf]
    · intro i l; simp [update,l.ne',Nat.not_lt_of_ge l.le]
  · intro t i
    exact congrArg (w t).2 (show (⟨i.val % m,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ : Fin m) = i from Fin.ext (Nat.mod_eq_of_lt i.isLt))

variable [Monoid M] [DecidableEq M]

def snapshotAt (B : Buffers M) (m : ℕ) : Device M m :=
  fun i => testsFor (summaries (B i.val))

def addTo (s : Device M m) (a : ChoiceRow M m) (j : Fin m) :=
  appendTests (s j) (a.2 j)

def advanceDevice (s : Device M m) (a : ChoiceRow M m) : Device M m :=
  fun j => if j.val < a.1.val then testsFor [] else
    if j.val = a.1.val then addTo s a j else s j

def deviceAt (w : ℕ → ChoiceRow M m) :=
  wordScan (fun _ => testsFor []) advanceDevice w

theorem matching_device (h : Records P U w) (t : ℕ) : deviceAt w t = snapshotAt (P t) m := by
  induction t with
  | zero =>
    funext i
    simp only [snapshotAt,h.1.1]
    rfl
  | succ t ih =>
    change advanceDevice (deviceAt w t) (w t) = _
    rw [ih]
    funext i
    have z := (h.1.2 t).2
    change (if i.val < depthAt w t then testsFor [] else if i.val = depthAt w t
      then addTo _ _ i else _) = testsFor (summaries (P (t+1) i.val))
    split
    · rename_i l; rw [(z.flush _ l).1]; rfl
    split
    · rename_i e
      have eq : P (t+1) i.val = P t i.val ++ [U t i.val] := by rw [e,z.keep]
      simp only [addTo,snapshotAt,eq,← h.2 t i,append_tests,summaries,List.map_append,
        List.map_cons,List.map_nil]
    · rw [z.higher _ (by omega)]; rfl

omit [Monoid M] [DecidableEq M] in
theorem finite_device [Finite M] (m : ℕ) : Finite (Device M m) := by
  let _ := snapshot_finite (M := M)
  unfold Device
  infer_instance

def collect (s : Device M m) : ℕ → M
  | 0 => 1
  | j+1 => (if h : j < m then (s ⟨j,h⟩).1 else 1) * collect s j

theorem collect_exact (B : Buffers M) (j : ℕ) (le : j ≤ m) :
    collect (snapshotAt B m) j = aggregate B j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [collect,dite_eq_left (show j < m from le),aggregate,ih (by omega)]; rfl

noncomputable def reportOf (s : Device M m) (a : ChoiceRow M m) : Report M m :=
  (a.1,a.2,fun j => decide (∀ i : Fin m, i.val ≤ j.val → (s i).2.1 = true),collect s m)

variable {Q C : Type} {r : ℕ}

theorem same_reports [DecidableEq (Letter Q C r)]
    {P : ℕ → Buffers (Letter Q C r)} {U : ℕ → ℕ → Block (Letter Q C r)}
    {w : ℕ → ChoiceRow (Letter Q C r) m} (h : Records P U w) :
    transmit (fun _ => testsFor []) advanceDevice reportOf w =
      reports P U (depthAt w) (fun t => (w t).1.isLt) := by
  funext t
  change reportOf (deviceAt w t) (w t) = _
  rw [matching_device h]
  refine Prod.ext rfl (Prod.ext (funext fun i => (h.2 t i).symm)
    (Prod.ext ?_ (collect_exact _ _ le_rfl)))
  funext j
  apply Bool.eq_iff_iff.mpr
  simp only [reportOf,reports,decide_eq_true_eq,snapshotAt,testsFor,summaries,
    List.isEmpty_iff,List.map_eq_nil_iff]
  exact ⟨fun g i l => g ⟨i,l.trans_lt j.isLt⟩ l,fun g i => g _⟩

end Parity
