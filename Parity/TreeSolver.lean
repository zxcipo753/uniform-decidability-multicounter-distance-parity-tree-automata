module
public import Parity.Inspector
public import Parity.WordSolver

@[expose] public section
namespace Parity

variable {S Q O R I : Type} {k d : ℕ}

theorem public_inputs (P : (ℕ → Ann S Q O R I × Bool) → Prop) :
    (∃ σ, ∀ (F : Builder S Q O R I) δ, follows F σ δ →
      P (fun i => (letters F δ i,δ i))) ↔ Reactive P := by
  constructor
  · rintro ⟨σ,h⟩
    let f := fun l a => σ (a::l)
    refine ⟨f,fun a => ?_⟩
    let F : Builder S Q O R I := fun l => a l.length
    let δ := answer f a
    have len : ∀ i, (past δ i).length = i := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih => rw [past,List.length_cons,ih]
    have e : letters F δ = a := by funext i; exact congrArg a (len i)
    have play : follows F σ δ := by
      intro i
      exact (congrArg (fun u => σ (past u (i+1))) e).symm
    have g := h F δ play
    rw [e] at g
    exact g
  · rintro ⟨f,h⟩
    let σ : Inspector S Q O R I := fun l => match l with
      | [] => false
      | a::v => f v a
    refine ⟨σ,fun F δ play => ?_⟩
    have eq : answer f (letters F δ) = δ := funext fun i => (play i).symm
    have g := h (letters F δ)
    rw [eq] at g
    exact g

def treeLetter (A : TreeAut S Q O R k d) (a : Ann S Q O R I × Bool) :=
  privateLetter A a.1 a.2

theorem tree_positive (A : TreeAut S Q O R k d) (a : Ann S Q O R I × Bool)
    (x y : Q × I) (l : Label (Fin k) (d+1)) (h : (treeLetter A a).edge x y l) :
    0 < l.1.val := by
  obtain ⟨o,_,_,_,rfl⟩ := h
  exact Nat.succ_pos _

theorem inspector_target (A : TreeAut S Q O R k d) (i₀ : I) (n : ℕ) :
    J A i₀ n ↔ Reactive (Target (A.start,i₀) (treeLetter A) (reads (trueGuard _)) n) := by
  rw [← public_inputs]
  exact exists_congr fun σ => forall_congr' fun F => forall_congr' fun δ =>
    imp_congr_right fun _ => private_correct.trans ⟨fun a _ => a,fun h => h rfl⟩

variable [Fintype Q] [DecidableEq Q] [Fintype O]

def treeEdges [DecidableEq I] (A : TreeAut S Q O R k d) (a : Ann S Q O R I × Bool)
    (x y : Q × I) (l : Label (Fin k) (d+1)) : Decidable ((treeLetter A a).edge x y l) := by
  change Decidable (∃ o, let z := lookup A a.1 x.1 x.2 o
    a.2 = z.1.1 ∧ y.1 = z.1.2.1 ∧ y.2 = z.2 ∧ l = emit z.1.2.2.1 z.1.2.2.2)
  exact inferInstanceAs (Decidable (∃ o, a.2 = (lookup A a.1 x.1 x.2 o).1.1 ∧
    y.1 = (lookup A a.1 x.1 x.2 o).1.2.1 ∧ y.2 = (lookup A a.1 x.1 x.2 o).2 ∧
    l = emit (lookup A a.1 x.1 x.2 o).1.2.2.1 (lookup A a.1 x.1 x.2 o).1.2.2.2))

abbrev Slots (Q : Type) [Fintype Q] (k d : ℕ) := Fin (slotCount Q k d)
def testAll (S Q O R : Type) [Fintype Q] (k d : ℕ) :=
  trueGuard (Ann S Q O R (Slots Q k d) × Bool)

def treeCutoff (_A : TreeAut S Q O R k d) :=
  H k (serialWidth Q k) d
    (wordCutoff (Q × Slots Q k d) (Fin k) (d+1) (testAll S Q O R k d))

variable [Fintype S] [DecidableEq S] [DecidableEq O] [Fintype R] [DecidableEq R]
set_option synthInstance.maxSize 8192

def boundedTree (A : TreeAut S Q O R k d) :=
  decideWord (A.start,rootSlot A) (treeLetter A) (treeEdges A) (testAll S Q O R k d)

def uniformWitness (A : TreeAut S Q O R k d) : Option ℕ :=
  if boundedTree A then some (treeCutoff A) else none

variable [Nonempty R]

theorem uniform_decision (A : TreeAut S Q O R k d) :
    boundedTree A = true ↔ ∃ n, Universal A n := by
  rw [boundedTree,decide_word (A.start,rootSlot A) (treeLetter A) (treeEdges A)
      (testAll S Q O R k d) (tree_positive A),
    monitored_uniform A (observer_exists A _)]
  exact exists_congr fun n => (inspector_target A (rootSlot A) n).symm

theorem uniform_bound (A : TreeAut S Q O R k d) (yes : boundedTree A = true) :
    Universal A (treeCutoff A) := by
  rw [boundedTree,decide_word (A.start,rootSlot A) (treeLetter A) (treeEdges A)
      (testAll S Q O R k d) (tree_positive A),
    word_cutoff (A.start,rootSlot A) (treeLetter A) (testAll S Q O R k d) (tree_positive A)] at yes
  exact uniform_upper ((inspector_target A (rootSlot A) _).mpr yes)

theorem uniform_boundedness (A : TreeAut S Q O R k d) :
    (uniformWitness A = none ↔ ¬ ∃ n, ∀ t, D A t n) ∧
    ∀ n, uniformWitness A = some n → ∀ t, D A t n := by
  constructor
  · change _ ↔ ¬ ∃ n, Universal A n
    rw [← uniform_decision A]
    simp [uniformWitness]
  intro n e
  unfold uniformWitness at e
  split at e
  · obtain rfl := Option.some.inj e
    exact uniform_bound A (by assumption)
  · contradiction

end Parity
