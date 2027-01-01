module
public import Parity.RightEquivalence

@[expose] public section
namespace Parity
variable {X Y D E H : Type}

def notMachine (M : Machine H) : Machine H := { M with accept := fun s => !(M.accept s) }

theorem reads_not (M : Machine H) (w : ℕ → H) :
    reads (notMachine M) w ↔ ¬ reads M w := by
  simp only [notMachine,reads,Bool.not_eq_true',Bool.eq_false_iff]; rfl

def indirectMove (edge : H → Y → D → Y → Prop) (event : H → E) (M : Machine (D × E))
    (b : H) (x y : Y × Memory M) (j : Fin (levelsOf M + 1)) :=
  ∃ a, edge b x.1 a y.1 ∧ (compileGame M).step x.2 a (event b) = (y.2,j)

variable [Fintype Y] [DecidableEq Y] [Fintype D]

def allTraceMachine (start : Y) (edge : H → Y → D → Y → Prop)
    (ed : ∀ b x a y, Decidable (edge b x a y)) (event : H → E) (M : Machine (D × E)) :=
  let N := notMachine M
  notMachine (parityMachine (start,(compileGame N).init) (indirectMove edge event N)
    (by intro b x y j; unfold indirectMove; let _ := ed; infer_instance))

theorem reads_traces (start : Y) (edge : H → Y → D → Y → Prop)
    (ed : ∀ b x a y, Decidable (edge b x a y)) (event : H → E)
    (M : Machine (D × E)) (w : ℕ → H) :
    reads (allTraceMachine start edge ed event M) w ↔
    ∀ a : ℕ → D, (∃ y : ℕ → Y, y 0 = start ∧ ∀ i, edge (w i) (y i) (a i) (y (i+1))) →
      reads M (fun i => (a i,event (w i))) := by
  rw [allTraceMachine,reads_not,machine_parity]
  let N := notMachine M
  let G := compileGame N
  constructor
  · rintro no a ⟨y,h,steps⟩
    by_contra bad
    let x : ℕ → Memory N := Nat.rec G.init (fun i s => (G.step s (a i) (event (w i))).1)
    exact no ⟨fun i => (y i,x i),fun i => (G.step (x i) (a i) (event (w i))).2,
      Prod.ext h rfl,fun i => ⟨a i,steps i,rfl⟩,
      (compile_correct N a (event ∘ w) x rfl (fun _ => rfl)).mp ((reads_not _ _).mpr bad)⟩
  rintro ok ⟨x,u,init,legal,win⟩
  choose a step e using legal
  have run := compile_correct N a (event ∘ w) (Prod.snd ∘ x) (congrArg Prod.snd init)
    (fun i => (congrArg Prod.fst (e i)).symm)
  have even := (wins_congr (p := fun i => (u i).val) (q := fun i =>
      ((compileGame N).step (x i).2 (a i) (event (w i))).2.val) 0
      (fun i _ => by rw [e])).mp win
  exact (reads_not _ _).mp (run.mpr even) (ok a ⟨Prod.fst ∘ x,congrArg Prod.fst init,step⟩)

variable {k d : ℕ}

def capTick (n : ℕ) (s : Option (BVec k n)) (a : Symbol k d) : Option (BVec k n) :=
  s.bind fun v =>
    let z := vector a.2 (unpack v)
    if ∀ i, z i ≤ n then some (pack n z) else none

theorem ticks_exact (w : ℕ → Symbol k d) (n t : ℕ) :
    let s := wordScan (some (pack n 0)) (capTick n) w t
    (s.isSome = true ↔ ∀ i ≤ t, ∀ j, countTrace w i j ≤ n) ∧
    (s.isSome = true → s = some (pack n (countTrace w t))) := by
  induction t with
  | zero => simp [wordScan,countTrace]
  | succ t ih =>
    dsimp only at *
    rw [wordScan]
    let s := wordScan (some (pack n 0)) (capTick n) w t
    by_cases ok : s.isSome = true
    · have prev := ih.1.mp ok
      rw [ih.2 ok,capTick,Option.bind_some,unpack_pack (prev t le_rfl),← countTrace]
      dsimp only
      split
      · rename_i safe
        refine ⟨iff_of_true rfl ?_,fun _ => rfl⟩
        intro i le
        rcases le.eq_or_lt with rfl|lt
        · exact safe
        exact prev i (Nat.le_of_lt_succ lt)
      · rename_i no
        exact ⟨iff_of_false (by simp) (fun h => no (h (t+1) le_rfl)),by simp⟩
    have e : s = none := by cases h : s <;> simp_all
    change wordScan _ _ _ _ = _ at e
    rw [e]
    exact ⟨iff_of_false (by simp [capTick]) (fun h =>
      ok (ih.1.mpr (fun i l => h i (by omega)))),by simp [capTick]⟩

def traceMachine (k d n : ℕ) : Machine (Symbol k d × Unit) :=
  let safe := preMachine (some (pack (k := k) n 0))
    (fun s a => capTick n s a.1) (fun s _ => s.isSome) persist
  let even : Machine (Symbol k d × Unit) :=
    ⟨Unit,Fin (d+1),inferInstance,inferInstance,inferInstance,inferInstance,
      (),fun _ _ => (),fun _ a => a.1.1,fun s =>
        decide (∃ x ∈ s, x.val%2 = 0 ∧ ∀ y ∈ s, y.val ≤ x.val)⟩
  pairMachine even safe (· && ·)

theorem trace_machine (w : ℕ → Symbol k d) (n : ℕ) :
    reads (traceMachine k d n) (fun i => (w i,())) ↔
      Wins (fun i => (w i).1.val) ∧ ∀ i j, countTrace w i j ≤ n := by
  rw [traceMachine,reads_inter,reads_pre,reads_persist]
  apply and_congr
  · rw [recurrent_wins w (fun y => y.1.val)]
    change decide (∃ x ∈ recurrent (fun i => (w i).1),
      x.val%2 = 0 ∧ ∀ y ∈ recurrent (fun i => (w i).1), y.val ≤ x.val) = true ↔ _
    rw [decide_eq_true_iff,← show (recurrent w).image Prod.fst =
        recurrent (fun i => (w i).1) from image_limit w Prod.fst]
    simp [Finset.mem_image]
  have eq : ∀ i, wordScan (some (pack n 0))
        (fun s (a : Symbol k d × Unit) => capTick n s a.1) (fun i => (w i,())) i =
        wordScan (some (pack n 0)) (capTick n) w i := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [wordScan,ih]; rfl
  unfold transmit
  simp only [eq]
  exact ⟨fun h i => (ticks_exact w n i).1.mp (h i) i le_rfl,
    fun h i => (ticks_exact w n i).1.mpr (fun j _ => h j)⟩

end Parity
