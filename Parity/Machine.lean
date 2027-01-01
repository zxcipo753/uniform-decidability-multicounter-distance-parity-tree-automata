module
public import Parity.Reactive

@[expose] public section
namespace Parity

structure Machine (A : Type) where
  X : Type
  Y : Type
  fx : Fintype X
  fy : Fintype Y
  dx : DecidableEq X
  dy : DecidableEq Y
  start : X
  step : X → A → X
  out : X → A → Y
  accept : Finset Y → Bool

attribute [instance] Machine.fx Machine.fy Machine.dx Machine.dy
variable {A B X J : Type}

def reads (M : Machine A) (w : ℕ → A) :=
  M.accept (recurrent (transmit M.start M.step M.out w)) = true

theorem image_limit {Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y] (x : ℕ → X) (f : X → Y) :
    (recurrent x).image f = recurrent (f ∘ x) := by
  ext y
  simp only [Finset.mem_image,recurrent_mem (w := f ∘ x),Function.comp_apply]
  exact (often_recurrent x (fun u => f u = y)).symm

abbrev preMachine [Fintype X] [DecidableEq X] (x : X) (f : X → A → X) (a : X → A → B)
    (M : Machine B) : Machine A :=
  ⟨X × M.X,M.Y,inferInstance,inferInstance,inferInstance,inferInstance,(x,M.start),
    fun s b => (f s.1 b,M.step s.2 (a s.1 b)),fun s b => M.out s.2 (a s.1 b),M.accept⟩

theorem reads_pre [Fintype X] [DecidableEq X] (x : X) (f : X → A → X) (a : X → A → B)
    (M : Machine B) (w : ℕ → A) :
    reads (preMachine x f a M) w ↔ reads M (transmit x f a w) := by
  let N := preMachine x f a M
  have eq : ∀ i, wordScan N.start N.step w i =
      (wordScan x f w i,wordScan M.start M.step (transmit x f a w) i) := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [wordScan,ih]; rfl
  have same : transmit N.start N.step N.out w =
      transmit M.start M.step M.out (transmit x f a w) := by
    funext i; unfold transmit; rw [eq]; rfl
  change M.accept (recurrent (transmit N.start N.step N.out w)) = true ↔ _
  rw [same]; rfl

abbrev pairMachine (M N : Machine A) (join : Bool → Bool → Bool) : Machine A :=
  ⟨M.X × N.X,M.Y × N.Y,inferInstance,inferInstance,inferInstance,inferInstance,
    (M.start,N.start),fun s b => (M.step s.1 b,N.step s.2 b),
    fun s b => (M.out s.1 b,N.out s.2 b),
    fun t => join (M.accept (t.image Prod.fst)) (N.accept (t.image Prod.snd))⟩

theorem reads_pair (M N : Machine A) (join : Bool → Bool → Bool) (w : ℕ → A) :
    reads (pairMachine M N join) w ↔ join (M.accept (recurrent (transmit M.start M.step M.out w)))
      (N.accept (recurrent (transmit N.start N.step N.out w))) = true := by
  let D := pairMachine M N join
  have eq : ∀ i, wordScan D.start D.step w i =
      (wordScan M.start M.step w i,wordScan N.start N.step w i) := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [wordScan,ih]; rfl
  change join (M.accept ((recurrent (transmit D.start D.step D.out w)).image Prod.fst))
    (N.accept ((recurrent (transmit D.start D.step D.out w)).image Prod.snd)) = true ↔ _
  rw [image_limit,image_limit]
  simp only [Function.comp_def,transmit,eq]
  rfl

abbrev someMachine [Fintype J] [DecidableEq J] (a : J → A → B) (M : Machine B) : Machine A :=
  ⟨J → M.X,J → M.Y,inferInstance,inferInstance,inferInstance,inferInstance,
    fun _ => M.start,fun x u j => M.step (x j) (a j u),fun x u j => M.out (x j) (a j u),
    fun t => decide (∃ j, M.accept (t.image (fun f => f j)) = true)⟩

theorem reads_some [Fintype J] [DecidableEq J] (a : J → A → B) (M : Machine B) (w : ℕ → A) :
    reads (someMachine a M) w ↔ ∃ j, reads M (a j ∘ w) := by
  let N := someMachine a M
  have eq : ∀ i j, wordScan N.start N.step w i j = wordScan M.start M.step (a j ∘ w) i := by
    intro i j
    induction i with
    | zero => rfl
    | succ i ih =>
      change M.step (wordScan N.start N.step w i j) _ = _
      rw [ih]; rfl
  change decide (∃ j, M.accept ((recurrent (transmit N.start N.step N.out w)).image
    (fun f => f j)) = true) = true ↔ _
  rw [decide_eq_true_iff]
  apply exists_congr
  intro j
  rw [image_limit]
  have same : (fun f => f j) ∘ transmit N.start N.step N.out w =
      transmit M.start M.step M.out (a j ∘ w) := by
    funext i
    change M.out (wordScan N.start N.step w i j) _ = _
    rw [eq]; rfl
  rw [same]; rfl

abbrev flash [Fintype X] [DecidableEq X] (x : X) (f : X → A → X) (p : X → A → Bool) :
    Machine A := ⟨X,Bool,inferInstance,inferInstance,inferInstance,inferInstance,x,f,p,
      fun t => decide (true ∈ t)⟩

theorem reads_flash [Fintype X] [DecidableEq X] (x : X) (f : X → A → X) (p : X → A → Bool)
    (w : ℕ → A) : reads (flash x f p) w ↔ Often (fun i => p (wordScan x f w i) (w i) = true) :=
  by
    change decide (true ∈ recurrent (transmit x f p w)) = true ↔ _
    rw [decide_eq_true_iff,recurrent_mem]; rfl

end Parity
