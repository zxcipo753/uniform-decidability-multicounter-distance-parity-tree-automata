module
public import Parity.MixedBounds
public import Parity.GraphDecision
public import Mathlib.Computability.Primrec.List

@[expose] public section
namespace Parity
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 32768

abbrev Sizes := ℕ × ℕ
def sizes {Z : Type} (M : Machine Z) : Sizes := (Fintype.card M.X,Fintype.card M.Y)
def pairedSize (a b : Sizes) : Sizes := (a.1*b.1,a.2*b.2)
def beforeSize (c : ℕ) (a : Sizes) : Sizes := (c*a.1,a.2)
def parallelSize (c : ℕ) (a : Sizes) : Sizes := (a.1^c,a.2^c)
def memSize (a : Sizes) := a.1 * (2^a.2)^a.2
def ageSize (c : ℕ) := (c+1)^c
def flowStep (c : ℕ) (a : Sizes) :=
  pairedSize (1,2) (pairedSize (ageSize c,2) (beforeSize (ageSize c) (parallelSize c a)))
def flowSize (c : ℕ) (s : ℕ) := Nat.rec (motive := fun _ => Sizes) (1,1)
  (fun _ a => flowStep c a) s
def paritySize (c d : ℕ) :=
  let w := c*(2*2)
  parallelSize (d+1) (beforeSize (2^w) (flowSize w w))

variable {A B X J : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]
theorem pair_size (M N : Machine A) (f : Bool → Bool → Bool) :
    sizes (pairMachine M N f) = pairedSize (sizes M) (sizes N) := by
  simp [pairMachine,pairedSize,sizes,Fintype.card_prod]

theorem pre_size (x : X) (f : X → A → X) (a : X → A → B) (M : Machine B) :
    sizes (preMachine x f a M) = beforeSize (Fintype.card X) (sizes M) := by
  simp [preMachine,sizes,beforeSize,Fintype.card_prod]

theorem some_size (a : J → A → B) (M : Machine B) :
    sizes (someMachine a M) = parallelSize (Fintype.card J) (sizes M) := by
  simp [someMachine,sizes,parallelSize]

theorem mem_size (M : Machine A) : Fintype.card (Memory M) = memSize (sizes M) := by
  simp [Memory,Recent,sizes,memSize,Fintype.card_prod,Fintype.card_finset]

theorem flash_size (x : X) (f : X → A → X) (a : X → A → Bool) :
    sizes (flash x f a) = (Fintype.card X,2) := by simp [flash,sizes]

theorem flow_size (s : ℕ) : sizes (flowMachine X s) = flowSize (Fintype.card X) s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [flowMachine_succ]
    simp only [pair_size,flash_size,pre_size,some_size,ih,Age,Fintype.card_fun,
      Fintype.card_fin,Fintype.card_unit]
    rfl

theorem parity_size {d : ℕ} (start : X) (move : A → X → X → Fin (d+1) → Prop)
    (dec : ∀ a x y j, Decidable (move a x y j)) :
    sizes (parityMachine start move dec) = paritySize (Fintype.card X) d := by
  unfold parityMachine buchiMachine
  simp only [some_size,pre_size,flow_size,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
    Fintype.card_finset]
  rfl

def checkSize (e : ℕ) := pairedSize (1,e+1) (beforeSize (1^0+1) (2,2))
def cmpSize (q z d e : ℕ) :=
  let t := checkSize e
  memSize (pairedSize (paritySize (z*memSize t) (2*t.2+1)) (paritySize q (d+1)))

variable {S Q O R Z U V : Type} [Fintype Q] [DecidableEq Q] [Fintype O] [Fintype Z]
  [DecidableEq Z] [Fintype V] {d e : ℕ}
theorem trace_size (e : ℕ) : sizes (traceMachine 0 e 0) = checkSize e := by
  unfold traceMachine persist
  rw [pair_size,pre_size,flash_size]
  simp [sizes,checkSize,BVec]

theorem cmp_size (P : TreeAut S Q O R 0 d) (B : TreeAut S Z U V 0 e) :
    Fintype.card (Memory (pairedMachine P B (pack (k := 0) 0 0) 0 0)) =
      cmpSize (Fintype.card Q) (Fintype.card Z) d e := by
  rw [mem_size,pairedMachine,pair_size]
  unfold atRight guardMachine allTraceMachine capMachine
  have neg {L : Type} (M : Machine L) : sizes (notMachine M) = sizes M := rfl
  have levels {L : Type} (M : Machine L) : levelsOf M = 2*(sizes M).2+1 := rfl
  have prod {L W : Type} [Fintype W] (M : Machine L) :
      Fintype.card (W × Memory M) = Fintype.card W * memSize (sizes M) := by
    rw [Fintype.card_prod,mem_size]
  simp only [neg,parity_size,levels,prod,trace_size]
  simp only [BVec,Fintype.card_prod,
    Fintype.card_fun,Fintype.card_fin,pow_zero,mul_one,cmpSize]


theorem small_failure {A : Type} (M : Machine (A × Bool)) {m : ℕ}
    (eq : Fintype.card (Memory M) = m) (h : ¬ Reactive (reads M)) :
    ∃ G : Generator A (Fin m), ∀ u, ¬ reads M (fun i => (unfoldTree G (past u i),u i)) := by
  obtain ⟨p,hp⟩ := (solve_rounds (compileGame M)).resolve_right
    (mt (plan_iff (compile_correct M)).mpr h)
  let f := Fintype.equivFinOfCardEq eq
  let R := compileGame M
  let G : Generator A (Fin m) := ⟨f R.init,fun x => p.2.1 (f.symm x),
    fun x b => f (R.step (f.symm x) (p.2.1 (f.symm x)) b).1⟩
  refine ⟨G,fun u good => ?_⟩
  let x := fun i => f.symm (memory G (past u i))
  let a := fun i => unfoldTree G (past u i)
  have init : x 0 = R.init := f.symm_apply_apply _
  have path : ∀ i, x (i+1) = (R.step (x i) (a i) (u i)).1 := fun _ => f.symm_apply_apply _
  exact plan_sound hp x a u init (fun _ => rfl) path ((compile_correct M a u x init path).mp good)

variable [Fintype S] [DecidableEq S] [DecidableEq O] [Fintype R] [DecidableEq R]
  [Nonempty R] [Fintype U] [DecidableEq U] [DecidableEq V] [Nonempty V]

theorem small_inclusion (P : TreeAut S Q O R 0 d) (B : TreeAut S Z U V 0 e) :
    (∀ t, D B t 0 → D P t 0) ↔
    ∀ G : GraphData S (cmpSize (Fintype.card Q) (Fintype.card Z) d e),
      D B (unfoldTree (generator G)) 0 → D P (unfoldTree (generator G)) 0 := by
  refine ⟨fun h _ => h _,fun h => ?_⟩
  by_contra no
  let i := pack (k := 0) 0 0
  let M := pairedMachine P B i 0 0
  have fail : ¬ Reactive (reads M) := fun ok => no ((include_level P B 0 0).mp
    ((decide_game M).mpr ok))
  obtain ⟨G,hG⟩ := small_failure M (cmp_size P B) fail
  let F := unfoldTree G
  have deny : ∀ u, ¬ comparisonTarget P B i i 0 0 (fun j => (F (past u j),u j)) := by
    intro u
    apply mt _ (hG u)
    unfold M pairedMachine
    rw [reads_implies]
    exact fun win guard => (fixed_compiled (P.start,i) (pairedLetter P)
      (fun w => treeEdges P (w.1.1,w.2)) 0 _).mpr (win guard)
  let f := Prod.fst ∘ F
  let T := Prod.snd ∘ F
  have good : ∀ u, reads (guardMachine Prod.fst B i 0) (fun j => (F (past u j),u j)) :=
    fun u => by_contra fun bad => deny u (fun g => (bad g).elim)
  have yes : D B (inputTree f) 0 := table_strategy ((branch_tables B i 0 f Prod.fst T).mp
    (fun u => (guard_correct _ _ _ _ _).mp (good u)))
  let C := (G.init,fun x => (G.readout x).1.1,G.advance)
  have eq : unfoldTree (generator C) = inputTree f := by
    have z : ∀ l, memory (generator C) l = memory G l := by
      intro l
      induction l with
      | nil => rfl
      | cons b l ih => rw [memory,ih]; rfl
    funext l
    rw [unfoldTree,Function.comp_apply,z]
    rfl
  have inst := h C
  rw [eq] at inst
  obtain ⟨u,path⟩ := trace_runner (inst yes) i
  exact deny u (fun _ => private_correct.mp path)

end Parity
