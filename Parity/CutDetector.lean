module
public import Parity.GroupMonitor
public import Parity.StageMenu

@[expose] public section
namespace Parity
open scoped Classical

-- Depth, incoming matrices, the emptiness flags for initial stage
-- intervals, and the chronological prefix summary before the round.
abbrev Report (M : Type) (m : ℕ) := Fin m × (Fin m → M) × (Fin m → Bool) × M

variable {Q C M : Type} {m r : ℕ} {stable : ℕ → Prop}

def asFactor [Monoid M] (j : Fin m) (old : Bool) (a : Report M m) : FactorInput M :=
  ⟨a.2.2.1 j = true,old = true,a.1.val ≤ j.val,a.2.2.2,
    if j.val ≤ a.1.val then a.2.1 j else 1⟩

def factorWord [Monoid M] (j : Fin m) :=
  transmit false (fun _ a => decide (a.1 = j)) (asFactor (M := M) j)

def loopTest (p q : Q) (loop : Bool) (x : Letter Q C r) :=
  if loop then ∃ v, x.edge q q v ∧ loopOK v else ∃ v, x.edge p q v

def reportCut (p : Q) (stable : ℕ → Prop) (w : ℕ → Report (Letter Q C r) m) :=
  ∃ j : Fin m, stable j.val ∧ ∃ q, Pieces (loopTest p q) (factorWord j w)

def reportFair (stable : ℕ → Prop) (w : ℕ → Report M m) :=
  StageFair (fun i => (w i).1.val) stable m

theorem report_cut_test [Fintype Q] [Fintype C] (p : Q) (stable : ℕ → Prop) (r m : ℕ) :
    WordTest (A := Report (Letter Q C r) m) (reportCut p stable) := by
  unfold reportCut
  apply test_some
  intro j
  by_cases st : stable j.val
  · simp only [st,true_and]
    exact test_some (F := fun q w => Pieces (loopTest p q) (factorWord j w))
      (fun q => test_preimage false (fun _ a => decide (a.1 = j)) (asFactor j)
        (pieces_test (loopTest p q)))
  · simpa only [st,false_and] using test_empty (Report (Letter Q C r) m)

theorem test_not {A : Type} {P : (ℕ → A) → Prop} (test : WordTest P) :
    WordTest (fun w => ¬ P w) := test_pair test test (fun a _ => ¬ a)

theorem report_fair_test (stable : ℕ → Prop) (M : Type) (m : ℕ) :
    WordTest (A := Report M m) (reportFair stable) := by
  let bad := fun (j : Fin m) (w : ℕ → Report M m) =>
    ¬ stable j.val ∧ Often (fun i => j.val ≤ (w i).1.val) ∧ ¬ Often (fun i => j.val < (w i).1.val)
  have t : ∀ j, WordTest (bad j) := by
    intro j
    exact test_pair (often_test () (fun _ _ => ()) (fun _ (a : Report M m) => j.val ≤ a.1.val))
      (often_test () (fun _ _ => ()) (fun _ (a : Report M m) => j.val < a.1.val))
      (fun a b => ¬ stable j.val ∧ a ∧ ¬ b)
  apply test_congr (test_not (test_some t))
  intro w
  exact ⟨fun g j l st hit => by_contra fun no => g ⟨⟨j,l⟩,st,hit,no⟩,
    fun g ⟨j,h,y,z⟩ => z (g j.val j.isLt h y)⟩

variable {P : ℕ → Buffers (Letter Q C r)} {U : ℕ → ℕ → Block (Letter Q C r)}
  {D : ℕ → ℕ}

noncomputable def reports (P : ℕ → Buffers (Letter Q C r)) (U : ℕ → ℕ → Block (Letter Q C r))
    (D : ℕ → ℕ) (bound : ∀ i, D i < m) (i : ℕ) : Report (Letter Q C r) m :=
  (⟨D i,bound i⟩,fun j => (U i j.val).1,fun j => decide (∀ k ≤ j.val, P i k = []),aggregate (P i) m)

theorem factor_fields (bd : ∀ i, D i < m) (j : Fin m) (t : ℕ) :
    let f := factorWord j (reports P U D bd)
    ((f t).beginHere ↔ ∀ i ≤ j.val, P t i = []) ∧
    ((f t).boundary ↔ 0 < t ∧ D (t-1) = j.val) ∧
    ((f t).openStage ↔ D t ≤ j.val) ∧ (f t).prefixValue = aggregate (P t) m := by
  refine ⟨decide_eq_true_iff,?_,Iff.rfl,rfl⟩
  cases t with
  | zero => exact iff_of_false (by change false = true → False; simp) (by simp)
  | succ i =>
    change decide ((⟨D i,bd i⟩ : Fin m) = j) = true ↔ _
    simp [Fin.ext_iff]

theorem product_report (bd : ∀ i, D i < m) (j : Fin m) {a b : ℕ} (ab : a ≤ b) :
    intervalProd (factorWord j (reports P U D bd)) a b =
      (summaries (spanWord (stream U D j.val) a b)).prod := by
  induction b,ab using Nat.le_induction with
  | base => simp [interval_self,span_empty,summaries]
  | succ i le ih =>
    rw [intervalProd,ite_eq_left le,ih,spanWord,ite_eq_left le]
    simp [summaries,factorWord,transmit,asFactor,reports,stream]
    split <;> rename_i h <;> simp [h]

theorem cut_detected (bd : ∀ i, D i < m) (p : Q) (stable : ℕ → Prop) :
    CutEvent p P U D stable m ↔ reportCut p stable (reports P U D bd) := by
  have info := factor_fields (P := P) (U := U) bd
  constructor
  · rintro ⟨j,l,st,cut,inc,clear,no,hits,q,u,a,mono,entry,loops⟩
    let z : Fin m := ⟨j,l⟩
    have edge : ∀ i, 0 < i → (factorWord z (reports P U D bd) (cut i)).boundary := by
      rintro (_|i) hi
      · omega
      · exact (info z _).2.1.mpr ⟨hi.trans_le (inc.id_le _),hits i⟩
    have le := inc.monotone (Nat.zero_le (a 0))
    refine ⟨z,st,q,cut 0,cut ∘ a,(info z _).1.mpr clear,
      fun i g => (info z i).2.2.1.mpr (no i g),inc.comp mono,le,?_,?_,?_⟩
    · rcases (Nat.zero_le (a 0)).eq_or_lt with e|h
      · exact Or.inl (congrArg cut e)
      · exact Or.inr (edge _ h)
    · rw [Function.comp_apply,(info z _).2.2.2,product_report bd z le]
      exact ⟨u,entry⟩
    · intro i
      have lt := mono (Nat.lt_succ_self i)
      refine ⟨edge (a (i+1)) (lt_of_lt_of_le (Nat.succ_pos i) (mono.id_le _)),?_⟩
      simp only [Function.comp_apply]; rw [product_report bd z (inc.monotone lt.le)]
      exact loops i
  · rintro ⟨j,st,q,b,f,start,openS,mono,le,e,init,loop⟩
    have cuts : ∃ cut a : ℕ → ℕ, StrictMono cut ∧ cut 0 = b ∧
        (∀ i, D (cut (i+1)-1) = j.val) ∧ StrictMono a ∧ ∀ i, cut (a i) = f i := by
      rcases le.eq_or_lt with eq|lt
      · exact ⟨f,id,mono,eq.symm,fun i => ((info j _).2.1.mp (loop i).1).2,
          strictMono_id,fun _ => rfl⟩
      · let cut : ℕ → ℕ := fun i => Nat.casesOn i b f
        have inc : StrictMono cut := by
          apply strictMono_nat_of_lt_succ
          rintro (_|i)
          · exact lt
          · exact mono (Nat.lt_succ_self i)
        refine ⟨cut,Nat.succ,inc,rfl,?_,strictMono_nat_of_lt_succ (fun i => by omega),
          fun _ => rfl⟩
        rintro (_|i)
        · exact ((info j _).2.1.mp (e.resolve_left lt.ne)).2
        · exact ((info j _).2.1.mp (loop i).1).2
    obtain ⟨cut,a,inc,rfl,events,sel,eq⟩ := cuts
    rw [(info j _).2.2.2,product_report bd j le] at init
    obtain ⟨u,entry⟩ := (show ∃ u, (_ : Letter Q C r).edge p q u from init)
    refine ⟨j.val,j.isLt,st,cut,inc,(info j _).1.mp start,
      fun t g => (info j t).2.2.1.mp (openS t g),events,q,u,a,sel,?_,?_⟩
    · unfold groupSummary
      simp only [eq]; exact entry
    · intro i
      have g := (loop i).2
      rw [product_report bd j (mono.monotone (Nat.le_succ i))] at g
      unfold groupSummary
      rw [eq,eq]
      exact g

end Parity
