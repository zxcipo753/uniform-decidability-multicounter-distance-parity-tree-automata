module
public import Parity.SerialArena

@[expose] public section
namespace Parity
variable {X : Type} {T : Policy X} {k d : ℕ}

def BlockStep (T : Policy X) (k : ℕ) (m : ℕ) (x : X) (old p : ℕ)
    (l : ℕ) (y : X) (new : ℕ) :=
  (if m = 0 then l = k else l+1 = m ∧ p = 0) ∧
  let signal := if m = 0 then p else old
  if l = 0 then T x signal y else y = x ∧ new = signal

theorem block_paths {D : X → Prop}
    (win : ∀ (x : ℕ → X) (p : ℕ → ℕ),
      (∀ j, D (x j) ∧ p j < d+1 ∧ T (x j) (p j) (x (j+1))) → (Wins p ↔ False))
    (m : ℕ → ℕ) (x : ℕ → X) (old p : ℕ → ℕ)
    (good : ∀ j, D (x j) ∧ p j < d+1 ∧
      BlockStep T k (m j) (x j) (old j) (p j) (m (j+1)) (x (j+1)) (old (j+1))) :
    ¬ Wins p := by
  have ready : ∀ a, m (a+m a) = 0 := by
    suffices ∀ l a, m a = l → m (a+l) = 0 from fun a => this _ a rfl
    intro l
    induction l with
    | zero => exact fun _ z => z
    | succ l ih =>
      intro a ma
      have z := (good a).2.2.1
      rw [ma,ite_eq_right (Nat.succ_ne_zero _)] at z
      rw [show a+(l+1) = a+1+l by omega]
      exact ih _ (Nat.succ.inj z.1)
  have interval : ∀ a, m a = 0 → m (a+(k+1)) = 0 ∧ T (x a) (p a) (x (a+(k+1))) ∧
      ∀ r, 0 < r → r < k+1 → p (a+r) = 0 := by
    intro a ma
    have inv : ∀ r, 0 < r → r ≤ k+1 →
        m (a+r) + r = k+1 ∧
        if m (a+r) = 0 then T (x a) (p a) (x (a+r))
        else x (a+r) = x a ∧ old (a+r) = p a := by
      intro r hr
      induction r,hr using Nat.le_induction with
      | base =>
        intro _
        have g := (good a).2.2
        simp only [BlockStep,ma,↓reduceIte] at g
        exact ⟨congrArg Nat.succ g.1,g.2⟩
      | succ r _ ih =>
        intro le
        have h := ih (by omega)
        have nz : m (a+r) ≠ 0 := by omega
        rw [ite_eq_right nz] at h
        have g := (good (a+r)).2.2
        simp only [BlockStep,ite_eq_right nz,h.2.1,h.2.2] at g
        rw [← Nat.add_assoc a r 1]
        exact ⟨by have := g.1.1; omega,g.2⟩
    have z := inv (k+1) (Nat.succ_pos _) le_rfl
    have zero : m (a+(k+1)) = 0 := by omega
    rw [ite_eq_left zero] at z
    refine ⟨zero,z.2,fun r l u => ?_⟩
    have h := (inv r l u.le).1
    have g := (good (a+r)).2.2.1
    rw [ite_eq_right (by omega : m (a+r) ≠ 0)] at g
    exact g.2
  let a := 0 + m 0
  let f := fun j => a+j*(k+1)
  have next : ∀ j, f (j+1) = f j+(k+1) := by
    intro j; simp only [f,Nat.succ_mul,Nat.add_assoc]
  have boundary : ∀ j, m (f j) = 0 := by
    intro j
    induction j with
    | zero => simpa [f,a] using ready 0
    | succ j ih => rw [next]; exact (interval _ ih).1
  have lost := (win (x ∘ f) (p ∘ f) (fun j =>
    ⟨(good _).1,(good _).2.1,by simp only [Function.comp_apply,next]; exact (interval _ (boundary j)).2.1⟩)).mp
  intro even
  apply lost
  apply (padded_wins k).mp
  apply (wins_tail (p := p) a _).mp even
  intro l le
  let j := (l-a)/(k+1)
  let r := (l-a)%(k+1)
  have eq : l = f j + r := by
    have e : r + (k+1)*j = l-a := Nat.mod_add_div _ _
    rw [Nat.mul_comm] at e
    unfold f; omega
  change p l = if r = 0 then p (f j) else 0
  split
  · rename_i z; exact congrArg p (by omega)
  · rename_i z
    exact (congrArg p eq).trans ((interval _ (boundary j)).2.2 r
      (Nat.pos_of_ne_zero z) (Nat.mod_lt _ (Nat.succ_pos _)))

end Parity
