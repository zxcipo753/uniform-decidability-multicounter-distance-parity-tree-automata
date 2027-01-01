module
public import Parity.FlowMachine

@[expose] public section
namespace Parity
variable {A B X : Type} {d : ℕ}

abbrev Memory (M : Machine A) := M.X × Recent M.Y
abbrev levelsOf (M : Machine A) := 2*Fintype.card M.Y+1

theorem compileGame_bd {X : Type} [Fintype X] (t : Finset X → Prop) [inst : DecidablePred t]
    (s : Finset X) : 2 * s.card + (if t s then 0 else 1) < 2 * Fintype.card X + 1 + 1 :=
  Nat.lt_succ_of_le (Nat.add_le_add (Nat.mul_le_mul_left 2 (Finset.card_le_univ s))
    (by by_cases h : t s <;> simp [h]))

def compileGame (M : Machine (A × B)) : Rounds (Memory M) A B (levelsOf M) :=
  let t := fun s => M.accept s = true
  have bd : ∀ m y, recColour t (window m y) < levelsOf M+1 := fun m y => compileGame_bd t (window m y)
  ⟨(M.start,fun _ => ∅),fun x a b =>
    let y := M.out x.1 (a,b)
    ((M.step x.1 (a,b),remember x.2 y),⟨recColour t (window x.2 y),bd _ _⟩)⟩

def testsRounds (P : (ℕ → A × B) → Prop) (G : Rounds X A B d) :=
  ∀ (a : ℕ → A) (b : ℕ → B) (x : ℕ → X), x 0 = G.init →
    (∀ j, x (j+1) = (G.step (x j) (a j) (b j)).1) →
    (P (fun j => (a j,b j)) ↔ Wins (fun j => (G.step (x j) (a j) (b j)).2.val))

theorem compile_correct (M : Machine (A × B)) : testsRounds (reads M) (compileGame M) := by
  intro a b x init step
  let w := fun i => (a i,b i)
  have eq : ∀ i, wordScan M.start M.step w i = (x i).1 := by
    intro i
    induction i with
    | zero => rw [init]; rfl
    | succ i ih => rw [wordScan,ih,step]; rfl
  change reads M w ↔ _
  unfold reads transmit
  simp only [eq]
  exact (monitor_correct (w := fun i => M.out (x i).1 (w i)) (m := fun i => (x i).2)
    (fun s => M.accept s = true) (fun i => by rw [step]; rfl)).symm

variable {P : (ℕ → A × B) → Prop} [Fintype X] {G : Rounds X A B d}

def playStep (G : Rounds X A B d) (u : X → A → B) :=
  fun x a => (G.step x a (u x a)).1

theorem winning_table (readout : testsRounds P G) {p : Plan X (A → B) (d+1)}
    (hp : ValidPlan (exchange G) p) (a : ℕ → A) :
    P (fun i => (a i, transmit G.init (playStep G p.2.1) p.2.1 a i)) := by
  let x := wordScan G.init (playStep G p.2.1) a
  let b := transmit G.init (playStep G p.2.1) p.2.1 a
  apply (readout a b x rfl (fun _ => rfl)).mpr
  by_contra no
  exact plan_sound hp x (p.2.1 ∘ x) a rfl (fun _ => rfl) (fun _ => rfl)
    ((wins_next (d := d) (p := fun i => (G.step (x i) (a i) (b i)).2.val)
      (fun _ => Nat.le_of_lt_succ (G.step _ _ _).2.isLt)).mpr no)

theorem plan_iff (readout : testsRounds P G) :
    Reactive P ↔ ∃ p, ValidPlan (exchange G) p := by
  constructor
  · rintro ⟨f,hf⟩
    apply (solve_rounds G).resolve_left
    rintro ⟨p,hp⟩
    let next := fun s : X × List A =>
      let a := p.2.1 s.1
      ((G.step s.1 a (f s.2 a)).1,a::s.2)
    let s := fun i => Nat.rec (motive := fun _ => X × List A) (G.init,[]) (fun _ => next) i
    let x := fun i => (s i).1
    let a := fun i => p.2.1 (x i)
    have history : ∀ i, past a i = (s i).2 := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih => rw [past,ih]
    have path : ∀ i, x (i+1) = (G.step (x i) (a i) (answer f a i)).1 := by
      intro i
      unfold answer
      rw [history]
    exact plan_sound hp x a (answer f a) rfl (fun _ => rfl) path
      ((readout a (answer f a) x rfl path).mp (hf a))
  · rintro ⟨p,hp⟩
    refine ⟨fun l => p.2.1 (storeInput G.init (playStep G p.2.1) l),fun a => ?_⟩
    simp only [answer,history_scan]
    exact winning_table readout hp a

variable [Fintype A] [DecidableEq A] [Fintype B]

def winningPlans (M : Machine (A × B)) :=
  Finset.univ.filter (ValidPlan (exchange (compileGame M)))

def decideGame (M : Machine (A × B)) := decide ((winningPlans M).Nonempty)

theorem decide_game (M : Machine (A × B)) : decideGame M = true ↔ Reactive (reads M) := by
  rw [plan_iff (compile_correct M)]
  rw [decideGame,decide_eq_true_iff]
  simp only [winningPlans,Finset.Nonempty,Finset.mem_filter,Finset.mem_univ,true_and]

end Parity
