module
public import Parity.QueueDevice

@[expose] public section
namespace Parity
open scoped Classical

variable {A B X : Type}

def answer (f : List A → A → B) (a : ℕ → A) := fun i => f (past a i) (a i)

def Reactive (P : (ℕ → A × B) → Prop) :=
  ∃ f : List A → A → B, ∀ a, P (fun i => (a i,answer f a i))

def storeInput (z : X) (step : X → A → X) : List A → X
  | [] => z
  | a::l => step (storeInput z step l) a

theorem history_scan (z : X) (step : X → A → X) (a : ℕ → A) (i : ℕ) :
    storeInput z step (past a i) = wordScan z step a i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [past,storeInput,wordScan,ih]

theorem realizable {P : (ℕ → A × B) → Prop} (test : WordTest P) :
    Reactive P ↔ ∃ (X : Type) (_ : Fintype X) (z : X) (step : X → A → X) (out : X → A → B),
      ∀ a, P (fun i => (a i, transmit z step out a i)) := by
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨Y,_,d,G,readout⟩ := test_parity test
    rcases solve_rounds G with ⟨p,hp⟩|⟨p,hp⟩
    · let next := fun s : Y × List A =>
        let a := p.2.1 s.1
        ((G.step s.1 a (f s.2 a)).1,a::s.2)
      let s := fun i => Nat.rec (motive := fun _ => Y × List A) (G.init,[]) (fun _ => next) i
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
      exact False.elim (plan_sound hp x a (answer f a) rfl (fun _ => rfl) path
        ((readout a (answer f a) x rfl path).mp (hf a)))
    · let step := fun x a => (G.step x a (p.2.1 x a)).1
      refine ⟨Y,inferInstance,G.init,step,p.2.1,fun a => ?_⟩
      let x := wordScan G.init step a
      let b := transmit G.init step p.2.1 a
      apply (readout a b x rfl (fun _ => rfl)).mpr
      by_contra no
      exact plan_sound hp x (p.2.1 ∘ x) a rfl (fun _ => rfl) (fun _ => rfl)
        ((wins_next (d := d) (p := fun i => (G.step (x i) (a i) (b i)).2.val)
          (fun _ => Nat.le_of_lt_succ (G.step _ _ _).2.isLt)).mpr no)
  · rintro ⟨Y,_,z,step,out,h⟩
    refine ⟨fun l => out (storeInput z step l),fun a => ?_⟩
    simp only [answer,history_scan]
    exact h a

theorem always_test (p : A → Prop) : WordTest (fun w => ∀ i, p (w i)) := by
  let step := fun b : Bool => fun a => b && decide (p a)
  apply test_congr (often_test true step (fun b _ => b = true))
  intro w
  have all : ∀ t, wordScan true step w t = true ↔ ∀ i < t, p (w i) := by
    intro t
    induction t with
    | zero => simp [wordScan]
    | succ t ih =>
      rw [wordScan]
      simp only [step,Bool.and_eq_true,decide_eq_true_eq,ih]
      exact ⟨fun ⟨left,last⟩ i l => if e : i = t then e.symm ▸ last else left i (by omega),
        fun h => ⟨fun i l => h i (by omega),h t (by omega)⟩⟩
  constructor
  · intro h i
    obtain ⟨j,l,hj⟩ := h (i+1)
    exact (all j).mp hj i l
  · exact fun g i => ⟨i,le_rfl,(all i).mpr (fun j _ => g j)⟩

theorem test_map {P : (ℕ → B) → Prop} (f : A → B) (t : WordTest P) :
    WordTest (fun w => P (f ∘ w)) := test_preimage () (fun _ _ => ()) (fun _ => f) t

end Parity
