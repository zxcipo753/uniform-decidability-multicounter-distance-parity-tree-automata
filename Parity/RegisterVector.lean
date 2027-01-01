module
public import Parity.RegisterCopy
public import Mathlib.Computability.Primrec.List

@[expose] public section
namespace Parity
open List.Vector
set_option maxHeartbeats 2000000

abbrev VecN (m : ℕ) := List.Vector ℕ m
variable {m n : ℕ}

def readArgs (s : Bank) (p : Fin n → ℕ) : VecN n := ofFn fun i => s (p i)

def buildsReg (f : VecN n → ℕ) :=
  ∀ d (p : Fin n → ℕ), (∀ i, p i < d) → ∃ b, ∀ k ≥ b, ∃ G : RegBlock k,
    ∀ s, clearFrom s d → realizesReg G s (writeCell s d (f (readArgs s p)))

theorem reg_zero : buildsReg (n := 0) (fun _ => 0) := by
  intro d p _
  refine ⟨0,fun k _ => ⟨singleBlock 0,fun s h => ?_⟩⟩
  have eq : writeCell s d 0 = s := by
    funext i; by_cases e : i = d <;> simp [writeCell,e,h d le_rfl]
  rw [eq]; exact reg_idle k s

theorem reg_get (i : Fin n) : buildsReg (fun v : VecN n => v.get i) := by
  intro d p l
  refine ⟨d+2,fun k h => ?_⟩
  let r : Fin k := ⟨p i,by have := l i; omega⟩
  let a : Fin k := ⟨d+1,by omega⟩
  refine ⟨dupBlock r a d,fun s c => ?_⟩
  simp only [readArgs,get_ofFn]
  exact dup_reg r a d s (l _) (Nat.lt_succ_self d) (c d le_rfl) (c _ (Nat.le_succ d))

theorem reg_succ : buildsReg (fun v : VecN 1 => v.head.succ) := by
  intro d p l
  obtain ⟨b,h⟩ := reg_get (0 : Fin 1) d p l
  refine ⟨b,fun k w => ?_⟩
  obtain ⟨G,g⟩ := h k w
  refine ⟨seqBlock G (cellBlock d 1),fun s c => ?_⟩
  have f := reg_seq (g s c) (cell_inc _ d)
  have eq : writeCell (writeCell s d ((readArgs s p).get 0)) d
      (writeCell s d ((readArgs s p).get 0) d + 1) = writeCell s d (readArgs s p).head.succ := by
    funext r
    by_cases e : r = d <;> simp [writeCell,get_zero,e]
  rw [eq] at f; exact f

def loadedArgs (s t : Bank) (p : Fin m → ℕ) (g : Fin n → VecN m → ℕ) (d j : ℕ) :=
  (∀ r < d, t r = s r) ∧ (∀ i : Fin n, i.val < j → t (d+i.val) = g i (readArgs s p)) ∧
    clearFrom t (d+j)

theorem gather_args (g : Fin n → VecN m → ℕ) (hg : ∀ i, buildsReg (g i))
    (d : ℕ) (p : Fin m → ℕ) (small : ∀ i, p i < d) (j : ℕ) (hj : j ≤ n) :
    ∃ b, ∀ k ≥ b, ∃ G : RegBlock k, ∀ s, clearFrom s d →
       ∃ t, realizesReg G s t ∧ loadedArgs s t p g d j := by
  induction j with
  | zero =>
    exact ⟨0,fun k _ => ⟨singleBlock 0,fun s c => ⟨s,reg_idle k s,fun _ _ => rfl,
      fun _ l => (Nat.not_lt_zero _ l).elim,c⟩⟩⟩
  | succ j ih =>
    let i : Fin n := ⟨j,hj⟩
    obtain ⟨b,f⟩ := ih (by omega)
    obtain ⟨a,h⟩ := hg i (d+j) p (fun r => (small r).trans_le (by omega))
    refine ⟨max b a,fun k l => ?_⟩
    obtain ⟨G,u⟩ := f k (by omega)
    obtain ⟨B,v⟩ := h k (by omega)
    refine ⟨seqBlock G B,fun s c => ?_⟩
    obtain ⟨t,w,keep,done,clear⟩ := u s c
    have same : readArgs t p = readArgs s p := by
      unfold readArgs; exact congrArg ofFn (funext fun r => keep _ (small r))
    refine ⟨_,reg_seq w (v t clear),?_,?_,?_⟩
    · intro r b
      simp [writeCell,show r ≠ d+j by omega,keep r b]
    · intro r b
      by_cases e : r.val = j
      · have ri : r = i := Fin.ext e
        subst r; simp [writeCell,same,i]
      simp [writeCell,e,done r (by omega)]
    intro r b
    simp [writeCell,show r ≠ d+j by omega,clear r (by omega)]

end Parity
