module
public import Parity.UniversalMonitor
public import Parity.TreeSolver

@[expose] public section
namespace Parity

abbrev Double (W Z J U V : Type) := (W × RightCells Z J U V) × Bool
variable {S W Q O R I Z J U V : Type} {k d l e n b : ℕ}
    {A : TreeAut S Q O R k d} {B : TreeAut S Z U V l e}
    {i₀ : I} {j₀ : J}

def guarded (label : W → S) (B : TreeAut S Z U V l e) (j₀ : J)
    (b : ℕ) (w : ℕ → Double W Z J U V) :=
  ∀ a : ℕ → Symbol l e, (∃ x : ℕ → Z × J, x 0 = (B.start,j₀) ∧
    ∀ i, matching B (label (w i).1.1) (w i).1.2 (w i).2 (x i) (a i) (x (i+1))) →
      Wins (fun i => (a i).1.val) ∧ ∀ i j, countTrace a i j ≤ b

variable [Fintype Z] [DecidableEq Z] [Fintype V] [Fintype J] [DecidableEq J]

def matchDecision (B : TreeAut S Z U V l e) (s : S) (T : RightCells Z J U V) (a : Bool)
    (x : Z × J) (u : Symbol l e) (y : Z × J) : Decidable (matching B s T a x u y) := by
  unfold matching
  dsimp only
  infer_instance

def guardMachine (label : W → S) (B : TreeAut S Z U V l e) (j : J) (b : ℕ) :
    Machine (Double W Z J U V) :=
  allTraceMachine (B.start,j)
    (fun w => matching B (label w.1.1) w.1.2 w.2)
    (fun w => matchDecision B (label w.1.1) w.1.2 w.2) (fun _ => ()) (traceMachine l e b)

theorem guard_correct (label : W → S) (B : TreeAut S Z U V l e) (j : J) (b : ℕ)
    (w : ℕ → Double W Z J U V) : reads (guardMachine label B j b) w ↔ guarded label B j b w := by
  rw [guardMachine,reads_traces]
  exact forall_congr' fun a => imp_congr_right fun _ => trace_machine a b

omit [Fintype Z] [DecidableEq Z] [Fintype V] [Fintype J] [DecidableEq J] in
theorem branch_tables (B : TreeAut S Z U V l e) (j : J) (b : ℕ)
    (f : Tree W) (label : W → S) (T : Tree (RightCells Z J U V)) :
    (∀ u, guarded label B j b (fun i => ((f (past u i),T (past u i)),u i))) ↔
    safeTables B (label ∘ f) T j b := by
  constructor
  · intro ok x a init path
    choose v child data using path
    let u := fun i => (B.next (label (f (x i).1)) (x i).2.1
      (T (x i).1 (x i).2.1 (x i).2.2).1 (v i)).1
    have eq : ∀ i, past u i = (x i).1 := by
      intro i
      induction i with
      | zero => rw [init]; rfl
      | succ i ih => rw [past,ih]; exact (child i).symm
    refine ok u a ⟨fun i => (x i).2,congrArg Prod.snd init,?_⟩
    intro i
    simp only [eq]
    exact ⟨v i,rfl,data i⟩
  rintro ok u a ⟨x,init,path⟩
  refine ok (fun i => (past u i,x i)) a (Prod.ext rfl init) ?_
  intro i
  obtain ⟨v,dir,h⟩ := path i
  refine ⟨v,?_,h⟩
  exact congrArg (fun z => z :: past u i) dir

def pairedLetter (A : TreeAut S Q O R k d) (w : Double (Ann S Q O R I) Z J U V) :=
  privateLetter A w.1.1 w.2

def comparisonTarget (A : TreeAut S Q O R k d) (B : TreeAut S Z U V l e)
    (i : I) (j : J) (n b : ℕ) :=
  Target (A.start,i) (pairedLetter A) (reads (guardMachine Prod.fst B j b)) n

variable [Nonempty V]

theorem failure_from_tree {h : ℕ} (comp : Compression A i₀ n h)
    (enc : BVec l b → J) (dec : J → BVec l b) (inv : ∀ c, dec (enc c) = c)
    (start : enc (pack b 0) = j₀) {t : Tree S} (yes : D B t b) (no : ¬ D A t h) :
    startsFirst (fun w => ¬ comparisonTarget A B i₀ j₀ n b w) := by
  obtain ⟨f,rfl,deny⟩ := comp t no
  obtain ⟨T,safe⟩ := fill_tables yes enc dec inv
  rw [start] at safe
  refine ⟨fun p => (f p,T p),fun u win => deny u (private_correct.mpr (win ?_))⟩
  exact (guard_correct _ B j₀ b _).mpr ((branch_tables B j₀ b f Prod.fst T).mpr safe u)

theorem tree_from_failure (h : startsFirst (fun w => ¬ comparisonTarget A B i₀ j₀ n b w)) :
    ∃ t, D B t b ∧ ¬ D A t n := by
  obtain ⟨F,deny⟩ := h
  let f := Prod.fst ∘ F
  let T := Prod.snd ∘ F
  have good : ∀ u, reads (guardMachine Prod.fst B j₀ b) (fun i => (F (past u i),u i)) :=
    fun u => by_contra fun bad => deny u (fun g => (bad g).elim)
  have safe := (branch_tables B j₀ b f Prod.fst T).mp
    (fun u => (guard_correct _ _ _ _ _).mp (good u))
  refine ⟨inputTree f,table_strategy safe,fun yes => ?_⟩
  obtain ⟨u,path⟩ := trace_runner yes i₀
  exact deny u (fun _ => private_correct.mp path)

variable [Fintype Q] [Fintype I]

omit [Nonempty V] in
theorem paired_determined (A : TreeAut S Q O R k d) (B : TreeAut S Z U V l e)
    (i : I) (j : J) (n b : ℕ) :
    Reactive (comparisonTarget A B i j n b) ↔
      ¬ startsFirst (fun w => ¬ comparisonTarget A B i j n b w) := by
  have test : WordTest (comparisonTarget A B i j n b) := by
    let G : Machine (Double (Ann S Q O R I) Z J U V) := guardMachine Prod.fst B j b
    have g : WordTest (reads G) :=
      ⟨_,_,G.fx,G.fy,G.start,G.step,G.out,fun s => G.accept s = true,fun _ => Iff.rfl⟩
    have p := parity_test (A.start,i,pack (k := k) n 0)
      (privateMove A n (I := I))
    apply test_congr (test_pair g (test_map (fun w => (w.1.1,w.2)) p) (fun x y => x → y))
    intro w
    exact imp_congr_right fun _ =>
      (private_path A i n (fun t => (w t).1.1) (fun t => (w t).2)).symm.trans private_correct
  rw [first_determined (test_negative test)]
  simp only [not_not]

theorem inclusion_lower (i : I) (j : J) (h : ∀ t, D B t b → D A t n) :
    Reactive (comparisonTarget A B i j n b) := by
  apply (paired_determined _ _ _ _ _ _).mpr
  intro no
  obtain ⟨t,s,r⟩ := tree_from_failure no
  exact r (h t s)

theorem inclusion_upper {h : ℕ} (comp : Compression A i₀ n h)
    (enc : BVec l b → J) (dec : J → BVec l b) (inv : ∀ c, dec (enc c) = c)
    (start : enc (pack b 0) = j₀) (win : Reactive (comparisonTarget A B i₀ j₀ n b)) :
    ∀ t, D B t b → D A t h :=
  fun _ yes => by_contra fun no => (paired_determined _ _ _ _ _ _).mp win
    (failure_from_tree comp enc dec inv start yes no)

end Parity
