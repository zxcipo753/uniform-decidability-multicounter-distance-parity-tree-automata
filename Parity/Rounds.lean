module
public import Parity.Folding
public import Parity.Splice

@[expose] public section
namespace Parity

-- Each round the first player picks an announcement, the second
-- responds, and a deterministic monitor emits a priority.
structure Rounds (X L Y : Type) (d : ℕ) where
  init : X
  step : X → L → Y → X × Fin (d+1)

variable {X L Y : Type} {d : ℕ}

def firstRule (G : Rounds X L Y d) : Rule X :=
  fun x F => ∃ a, ∀ b, F (G.step x a b).2.val (G.step x a b).1

def exchange (G : Rounds X L Y d) : Rounds X (L → Y) L (d+1) :=
  ⟨G.init,fun x f a => let e := G.step x a (f a); (e.1,e.2.succ)⟩

theorem wins_next {p : ℕ → ℕ} (bd : ∀ j, p j ≤ d) :
    Wins (fun j => p j + 1) ↔ ¬ Wins p := by
  obtain ⟨e,peak⟩ := finite_peak d ⟨0,fun i _ => bd i⟩
  obtain ⟨l,low⟩ := peak.1
  have shifted : Peak (fun j => p j + 1) (e+1) := by
    refine ⟨⟨l,fun j h => Nat.succ_le_succ (low j h)⟩,?_⟩
    intro a
    obtain ⟨j,g,h⟩ := peak.2 a
    exact ⟨j,g,congrArg Nat.succ h⟩
  constructor
  · rintro ⟨j,a,x⟩ ⟨i,b,y⟩
    have := peak_unique x shifted
    have := peak_unique y peak
    omega
  · intro h
    have ne : e%2 ≠ 0 := fun a => h ⟨e,a,peak⟩
    exact ⟨e+1,by omega,shifted⟩

theorem exchange_region {G : Rounds X L Y d} {D : X → Prop}
    (h : Region (dual (firstRule G)) (d+1) (¬ False) D) :
    Region (firstRule (exchange G)) (d+2) False D := by
  classical
  obtain ⟨T,l,c,w⟩ := h
  let U := fun (x : X) (p : ℕ) (y : X) => 0 < p ∧ T x (p-1) y
  refine ⟨U,?_,?_,?_⟩
  · intro x dx
    have f := l x dx
    unfold dual firstRule at f
    push Not at f
    choose b hb using f
    exact ⟨b,fun a => ⟨Nat.succ_pos _,hb a⟩⟩
  · rintro x p y dx lt ⟨pos,e⟩
    exact c _ _ _ dx (by omega) e
  · intro x p path
    let q := fun i => p i - 1
    have bd : ∀ i, q i ≤ d := by
      intro i
      have := (path i).2.1
      unfold q
      omega
    have win := (w x q (fun i => ⟨(path i).1,Nat.lt_succ_of_le (bd i),(path i).2.2.2⟩)).mpr
      (fun a => a)
    have eq : (fun i => q i + 1) = p := funext fun i => Nat.sub_add_cancel (path i).2.2.1
    exact iff_false_intro (fun good => (wins_next bd).mp (eq.symm ▸ good) win)

abbrev Plan (X L : Type) (d : ℕ) [Fintype X] :=
  (X → Bool) × (X → L) × (X → Fin (d+1) → Fin (Fintype.card X + 1))

variable [Fintype X] {G : Rounds X L Y d}

def ValidPlan (G : Rounds X L Y d) (P : Plan X L d) :=
  P.1 G.init = true ∧ ∀ x, P.1 x = true → ∀ b,
    let e := G.step x (P.2.1 x) b
    P.1 e.1 = true ∧ Progress e.2.val (P.2.2 x) (P.2.2 e.1)

instance checkPlan [Fintype Y] (G : Rounds X L Y d) :
    DecidablePred (ValidPlan G) := by
  intro P
  unfold ValidPlan Progress
  dsimp only
  infer_instance

theorem region_plan {D : X → Prop} (root : D G.init)
    (h : Region (firstRule G) (d+1) False D) : ∃ P, ValidPlan G P := by
  classical
  obtain ⟨T,l,c,w⟩ := h
  obtain ⟨r,hr⟩ := progress_ranks w
  obtain ⟨a₀,_⟩ := l _ root
  have act : ∀ x, ∃ a, D x → ∀ b, T x (G.step x a b).2.val (G.step x a b).1 := by
    intro x
    by_cases dx : D x
    · obtain ⟨a,m⟩ := l _ dx
      exact ⟨a,fun _ => m⟩
    · exact ⟨a₀,fun g => (dx g).elim⟩
  choose a ha using act
  let f := fun j x => r x j
  let H : X → Fin (d+1) → Fin (Fintype.card X+1) :=
    fun x j => ⟨orderCode (f j) x,Nat.lt_succ_of_le (Finset.card_le_univ _)⟩
  refine ⟨(fun x => decide (D x),a,H),decide_eq_true root,?_⟩
  intro x mem b
  have dx : D x := of_decide_eq_true mem
  have e := ha x dx b
  have dy := c _ _ _ dx (G.step x (a x) b).2.isLt e
  refine ⟨decide_eq_true dy,?_⟩
  intro j even le
  have z := hr _ _ _ dx e j even le
  exact ⟨orderCode_le (f := f j) z.1,fun eq => orderCode_lt (f := f j) (z.2 eq)⟩

theorem solve_rounds (G : Rounds X L Y d) :
    (∃ P, ValidPlan G P) ∨ ∃ P, ValidPlan (exchange G) P := by
  obtain ⟨D,h,k⟩ := positional (firstRule G) (d+1) False
  by_cases root : D G.init
  · exact Or.inl (region_plan root h)
  · exact Or.inr (region_plan (G := exchange G) root (exchange_region k))

theorem plan_sound {P : Plan X L d} (h : ValidPlan G P)
    (x : ℕ → X) (a : ℕ → L) (b : ℕ → Y) (init : x 0 = G.init)
    (moves : ∀ i, a i = P.2.1 (x i))
    (steps : ∀ i, x (i+1) = (G.step (x i) (a i) (b i)).1) :
    ¬ Wins (fun i => (G.step (x i) (a i) (b i)).2.val) := by
  have mem : ∀ i, P.1 (x i) = true := by
    intro i
    induction i with
    | zero => rw [init]; exact h.1
    | succ i ih => rw [steps i,moves i]; exact (h.2 _ ih _).1
  apply progress_loses (fun i => P.2.2 (x i)) (fun i => (G.step _ _ _).2.isLt)
  intro i
  rw [steps i,moves i]
  exact (h.2 _ (mem i) _).2

theorem exclusive_plans {P : Plan X L d} {Z : Plan X (L → Y) (d+1)}
    (h : ValidPlan G P) (g : ValidPlan (exchange G) Z) : False := by
  let f := fun x => (G.step x (P.2.1 x) (Z.2.1 x (P.2.1 x))).1
  let x := fun i => Nat.rec (motive := fun _ => X) G.init (fun _ => f) i
  let a := P.2.1 ∘ x
  let b := fun i => Z.2.1 (x i) (a i)
  have lose := plan_sound h x a b rfl (fun _ => rfl) (fun _ => rfl)
  exact plan_sound g x (Z.2.1 ∘ x) a rfl (fun _ => rfl) (fun _ => rfl)
    ((wins_next (d := d) (p := fun i => (G.step (x i) (a i) (b i)).2.val)
      (fun i => Nat.le_of_lt_succ (G.step _ _ _).2.isLt)).mpr lose)

variable [DecidableEq X] [Fintype L] [Fintype Y] [DecidableEq L]
  [Encodable X] [Encodable L] [Encodable Y]

-- Finite search chooses the winner, then enumerates a certified strategy
-- for that player. Both outputs are actual tables.
def solveFinite (G : Rounds X L Y d) :
    { P // ValidPlan G P } ⊕ { P // ValidPlan (exchange G) P } :=
  if h : ∃ P, ValidPlan G P then
    .inl (selectFinite h)
  else
    let g := (solve_rounds G).resolve_left h
    .inr (selectFinite g)

theorem solver_correct (G : Rounds X L Y d) :
    (solveFinite G).isLeft = true ↔ ∃ P, ValidPlan G P := by
  unfold solveFinite
  split <;> simp_all

end Parity
