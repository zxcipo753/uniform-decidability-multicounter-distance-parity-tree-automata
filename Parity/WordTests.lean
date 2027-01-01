module
public import Parity.Recurrence
public import Parity.PublicGame

@[expose] public section
namespace Parity
open scoped Classical

variable {A B X Y J : Type}

def wordScan (x : X) (f : X → A → X) (w : ℕ → A) : ℕ → X
  | 0 => x
  | i+1 => f (wordScan x f w i) (w i)

def transmit (x : X) (f : X → A → X) (out : X → A → B) (w : ℕ → A) :=
  fun i => out (wordScan x f w i) (w i)

-- The two finite types are the machine states and the observable colours.
def WordTest (P : (ℕ → A) → Prop) :=
  ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (x : X) (f : X → A → X)
    (out : X → A → Y) (accept : Finset Y → Prop),
    ∀ w, P w ↔ accept (recurrent (transmit x f out w))

variable {P Q : (ℕ → A) → Prop}

theorem test_congr (h : WordTest P) (eq : ∀ w, P w ↔ Q w) : WordTest Q := by
  have e : P = Q := funext fun w => propext (eq w)
  exact e ▸ h

theorem often_test [Fintype X] (x : X) (f : X → A → X) (p : X → A → Prop) :
    WordTest (fun w => Often (fun i => p (wordScan x f w i) (w i))) := by
  let out := fun x a => decide (p x a)
  refine ⟨X,Bool,inferInstance,inferInstance,x,f,out,fun s => true ∈ s,fun w => ?_⟩
  simp only [recurrent_mem,transmit,out,decide_eq_true_eq]

theorem same_time [Fintype X] [Fintype Y] (x : ℕ → X) (f : X → Y) :
    (recurrent x).image f = recurrent (f ∘ x) := by
  ext y
  simp only [Finset.mem_image,recurrent_mem (w := f ∘ x),Function.comp_apply]
  exact (often_recurrent x (fun u => f u = y)).symm

theorem test_pair (p : WordTest P) (q : WordTest Q) (join : Prop → Prop → Prop) :
    WordTest (fun w => join (P w) (Q w)) := by
  obtain ⟨X,Y,_,_,x,f,a,r,h⟩ := p
  obtain ⟨Z,U,_,_,z,g,b,s,k⟩ := q
  let m := fun t : X × Z => fun u => (f t.1 u,g t.2 u)
  let o := fun t : X × Z => fun u => (a t.1 u,b t.2 u)
  refine ⟨X × Z,Y × U,inferInstance,inferInstance,(x,z),m,o,
    fun c => join (r (c.image Prod.fst)) (s (c.image Prod.snd)),fun w => ?_⟩
  have eq : ∀ j, wordScan (x,z) m w j = (wordScan x f w j,wordScan z g w j) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [wordScan,ih]; rfl
  dsimp only; rw [h,k,same_time,same_time]
  simp only [transmit,eq,o,Function.comp_def]
  rfl

theorem test_preimage [Fintype X] (x : X) (f : X → A → X) (a : X → A → B)
    {R : (ℕ → B) → Prop} (p : WordTest R) :
    WordTest (fun w => R (transmit x f a w)) := by
  obtain ⟨Z,U,_,_,z,g,b,s,k⟩ := p
  let m := fun t : X × Z => fun u => (f t.1 u,g t.2 (a t.1 u))
  let o := fun t : X × Z => fun u => b t.2 (a t.1 u)
  refine ⟨X × Z,U,inferInstance,inferInstance,(x,z),m,o,s,fun w => ?_⟩
  have eq : ∀ j, wordScan (x,z) m w j = (wordScan x f w j,wordScan z g (transmit x f a w) j) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [wordScan,ih]; rfl
  dsimp only; rw [k]
  have e : transmit z g b (transmit x f a w) = transmit (x,z) m o w := by
    funext i; unfold transmit; rw [eq]; rfl
  rw [e]

theorem test_empty (A : Type) : WordTest (fun _ : ℕ → A => False) :=
  ⟨Unit,Unit,inferInstance,inferInstance,(),fun _ _ => (),fun _ _ => (),fun _ => False,
    fun _ => Iff.rfl⟩

theorem test_some [Fintype J] {F : J → (ℕ → A) → Prop} (h : ∀ j, WordTest (F j)) :
    WordTest (fun w => ∃ j, F j w) := by
  suffices ∀ s : Finset J, WordTest (fun w => ∃ j ∈ s, F j w) by
    simpa only [Finset.mem_univ,true_and] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using test_empty A
  | @insert a s _ ih =>
    apply test_congr (test_pair (h a) ih Or)
    intro w
    simp

theorem test_parity {L B : Type} {P : (ℕ → L × B) → Prop} (p : WordTest P) :
    ∃ (X : Type) (_ : Fintype X) (d : ℕ) (G : Rounds X L B d),
      ∀ (a : ℕ → L) (b : ℕ → B) (x : ℕ → X), x 0 = G.init →
        (∀ j, x (j+1) = (G.step (x j) (a j) (b j)).1) →
        (P (fun j => (a j,b j)) ↔ Wins (fun j => (G.step (x j) (a j) (b j)).2.val)) := by
  obtain ⟨X,Y,_,_,z,f,o,t,h⟩ := p
  let d := 2*Fintype.card Y+1
  have bd : ∀ m y, recColour t (window m y) < d+1 := by
    intro m y
    have := Finset.card_le_univ (window m y)
    unfold recColour d
    split <;> omega
  let G : Rounds (X × Recent Y) L B d :=
    ⟨(z,fun _ => ∅),fun x a b =>
      let y := o x.1 (a,b)
      ((f x.1 (a,b),remember x.2 y),⟨recColour t (window x.2 y),bd _ _⟩)⟩
  refine ⟨_,inferInstance,d,G,?_⟩
  intro a b x init step
  let w := fun i => (a i,b i)
  have eq : ∀ i, wordScan z f w i = (x i).1 := by
    intro i
    induction i with
    | zero => rw [init]; rfl
    | succ i ih => rw [wordScan,ih,step]
  rw [h w]
  unfold transmit; simp only [eq]
  exact (monitor_correct (w := fun i => o (x i).1 (w i)) (m := fun i => (x i).2)
    t (fun i => by rw [step])).symm

end Parity
