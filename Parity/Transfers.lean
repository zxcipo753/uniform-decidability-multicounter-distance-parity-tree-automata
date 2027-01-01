module
public import Parity.TraceTests
public import Parity.Recurrence

@[expose] public section
namespace Parity

-- A finite unary transducer produces a bounded output on each transition
-- and has an optional last output. The latter can reject the input.
structure Unary (X : Type) where
  start : X
  step : X → X × ℕ
  last : X → Option ℕ

variable {X Q : Type} {n x y b : ℕ}

def scanUnary (A : Unary X) : ℕ → X × ℕ
  | 0 => (A.start,0)
  | i+1 =>
    let r := scanUnary A i
    let s := A.step r.1
    (s.1,r.2+s.2)

def outputOf (A : Unary X) (u : ℕ) :=
  let z := scanUnary A u
  (A.last z.1).map (fun e => z.2+e)

def Finish (n z : ℕ) := z ≤ n ∧ n < z+1

-- Pair A is reset by its finish, so its next value is just the output.
-- Pair C counts the guessed input after the common delay.
def Transfer (A : Unary X) (n x y : ℕ) :=
  ∃ t u, Finish n (x+t) ∧ outputOf A u = some y ∧ Finish n (t+u)

theorem transfer_iff (A : Unary X) (n x y : ℕ) :
    Transfer A n x y ↔ x ≤ n ∧ outputOf A x = some y := by
  unfold Transfer Finish
  constructor
  · rintro ⟨t,u,⟨a,b⟩,h,c,d⟩
    exact ⟨by omega,by rwa [show x = u by omega]⟩
  · rintro ⟨a,h⟩
    exact ⟨n-x,x,⟨by omega,by omega⟩,h,by omega,by omega⟩

theorem transfer_prefix (A : Unary X) (out : outputOf A x = some y)
    (le : y ≤ n) (j : ℕ) (hj : j ≤ x) : (scanUnary A j).2 ≤ n := by
  have mono : Monotone (fun i => (scanUnary A i).2) := by
    apply monotone_nat_of_le_succ
    intro i
    rw [scanUnary]
    exact Nat.le_add_right _ _
  have g := mono hj
  dsimp only at g
  unfold outputOf at out
  dsimp only at out
  cases h : A.last (scanUnary A x).1 with
  | none => simp [h] at out
  | some z => simp [h] at out; omega

def singletonTest : Unary (Fin 3) :=
  ⟨0,fun i => (if i = 0 then 1 else 2,0),fun i => if i = 1 then some 0 else none⟩

theorem singleton_output (x : ℕ) : outputOf singletonTest x = some 0 ↔ x = 1 := by
  have rest : ∀ i, scanUnary singletonTest (i+2) = (2,0) := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [show i.succ+2 = i+2+1 by omega,scanUnary,ih]
      rfl
  match x with
  | 0 => decide
  | 1 => decide
  | i+2 => unfold outputOf; rw [rest]; simp [singletonTest]

theorem last_transfer (n x : ℕ) : Transfer singletonTest n x 0 ↔ x ≤ n ∧ x = 1 :=
  (transfer_iff ..).trans (and_congr_right fun _ => singleton_output _)

-- A finite accepting sequence explicitly includes the last singleton
-- test. Its input is the output of the preceding instruction.
def Process (n : ℕ) : List (Unary X) → ℕ → Prop
  | [], z => Transfer singletonTest n z 0
  | A :: as, z => ∃ y, Transfer A n z y ∧ Process n as y

def budget : List (Unary X) → ℕ → Option ℕ
  | [], z => if z = 1 then some 1 else none
  | A :: as, z => (outputOf A z).bind (fun y => (budget as y).map (max z))

theorem process_budget (as : List (Unary X)) (x n : ℕ) :
    Process n as x ↔ ∃ b ≤ n, budget as x = some b := by
  induction as generalizing x with
  | nil =>
    rw [Process,last_transfer,budget]
    split <;> simp_all
  | cons A as ih =>
    rw [Process,budget]
    simp only [transfer_iff,ih]
    cases eq : outputOf A x with
    | none => simp
    | some y =>
      simp only [Option.bind_some]
      constructor
      · rintro ⟨z,⟨lo,h⟩,c,le,g⟩
        obtain rfl := Option.some.inj h
        exact ⟨_,max_le lo le,by simp [g]⟩
      rintro ⟨c,l,h⟩
      cases e : budget as y with
      | none => simp [e] at h
      | some z =>
        simp [e] at h
        exact ⟨y,⟨by omega,rfl⟩,z,by omega,e⟩

theorem process_bound (as : List (Unary X)) (ok : Process n as x) : x ≤ n := by
  cases as with
  | nil => exact ((last_transfer ..).mp ok).1
  | cons A as =>
    obtain ⟨y,h,_⟩ := ok
    exact ((transfer_iff ..).mp h).1

theorem process_mono (as : List (Unary X)) (ok : Process n as x) (le : n ≤ b) :
    Process b as x := by
  obtain ⟨z,l,h⟩ := (process_budget ..).mp ok
  exact (process_budget ..).mpr ⟨z,l.trans le,h⟩

-- Once the suffix is ignored, the only input parameter is the length
-- of the initial unary block. The set of programs may depend on it.
def LengthLevel (runs : ℕ → List (Unary X) → Prop) (x n : ℕ) :=
  ∃ as, runs x as ∧ Process n as x

theorem length_stabilization (runs : ℕ → List (Unary X) → Prop) :
    (∃ b, ∀ m ≥ b, ∀ x, LengthLevel runs x m ↔ LengthLevel runs x b) ↔
    ∃ l, ∀ x n, LengthLevel runs x n → x ≤ l := by
  classical
  have mono : ∀ x n b, LengthLevel runs x n → n ≤ b → LengthLevel runs x b := by
    rintro x n b ⟨as,h,c⟩ le
    exact ⟨as,h,process_mono as c le⟩
  constructor
  · rintro ⟨b,h⟩
    refine ⟨b,fun x n c => ?_⟩
    obtain ⟨as,_,p⟩ := (h (max n b) (le_max_right _ _) x).mp
      (mono _ _ _ c (le_max_left _ _))
    exact process_bound as p
  rintro ⟨l,small⟩
  obtain ⟨b,h⟩ := uniform_time (fun i : Fin (l+1) => fun n =>
      (∃ m, LengthLevel runs i.val m) → LengthLevel runs i.val n) (by
    intro i
    by_cases e : ∃ m, LengthLevel runs i.val m
    · obtain ⟨n,c⟩ := e
      exact ⟨n,fun m le _ => mono _ _ _ c le⟩
    exact ⟨0,fun _ _ g => (e g).elim⟩)
  refine ⟨b,fun m le x => ⟨fun z => ?_,fun z => mono _ _ _ z le⟩⟩
  exact h b le_rfl ⟨x,Nat.lt_succ_of_le (small x m z)⟩ ⟨m,z⟩

-- Residual factors not encoded by a register must survive every step.
theorem residual_one {z c : ℕ} (final : z*c = 1) : z = 1 ∧ c = 1 :=
  by
    have a : z ≠ 0 := by intro e; simp [e] at final
    have d : c ≠ 0 := by intro e; simp [e] at final
    have := Nat.le_mul_of_pos_left c (Nat.pos_of_ne_zero a)
    have := Nat.le_mul_of_pos_right z (Nat.pos_of_ne_zero d)
    omega

theorem event_lengths (runs : ℕ → List (Unary X) → Prop) (event : ℕ → Prop)
    (sound : ∀ x n, LengthLevel runs x n → ∃ j, x = 2^j ∧ event j)
    (complete : ∀ j, event j → ∃ n, LengthLevel runs (2^j) n) :
    (∃ b, ∀ m ≥ b, ∀ x, LengthLevel runs x m ↔ LengthLevel runs x b) ↔
      ∃ l, ∀ j, event j → j ≤ l := by
  rw [length_stabilization]
  constructor
  · rintro ⟨l,h⟩
    refine ⟨l,fun j e => ?_⟩
    obtain ⟨n,w⟩ := complete j e
    exact (Nat.lt_two_pow_self (n := j)).le.trans (h _ n w)
  rintro ⟨l,h⟩
  refine ⟨2^l,fun x n c => ?_⟩
  obtain ⟨j,rfl,e⟩ := sound x n c
  exact Nat.pow_le_pow_right (by decide) (h j e)

end Parity
