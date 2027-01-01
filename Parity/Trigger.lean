module
public import Parity.Stable

@[expose] public section
namespace Parity
open scoped Classical

variable {D : Type} {x : ℕ → D} {i j r : ℕ}

-- The last cut of a monochromatic chain of r adjacent intervals.
def LastCut (x : ℕ → D) (i r : ℕ) :=
  ∃ f : ℕ → ℕ, f r = i ∧ (∀ a < r, f a < f (a+1)) ∧ ∀ a ≤ r, x (f a) = x i

theorem extend_cut (h : LastCut x i r) (ij : i < j) (eq : x i = x j) :
    LastCut x j (r+1) := by
  obtain ⟨f,endEq,inc,col⟩ := h
  refine ⟨fun a => if a ≤ r then f a else j,by simp,?_,?_⟩
  · intro a ar
    simp only
    split_ifs
    · exact inc _ (by omega)
    · rw [show a = r by omega,endEq]; exact ij
    all_goals omega
  · intro a _
    simp only
    split
    · rename_i le
      exact (col a le).trans eq
    · rfl

theorem repeated_colour [Fintype D] (x : ℕ → D) (R L : ℕ) (long : Fintype.card D * R < L) :
    ∃ i < L, LastCut x i R := by
  by_contra no
  let rank := fun i => Nat.findGreatest (LastCut x i) R
  have base : ∀ i, LastCut x i 0 := fun i => ⟨fun _ => i,rfl,by simp,by simp⟩
  have valid : ∀ i, LastCut x i (rank i) := fun i =>
    Nat.findGreatest_spec (Nat.zero_le _) (base i)
  have lt : ∀ i < L, rank i < R := by
    intro i h
    have b : rank i ≤ R := Nat.findGreatest_le _
    exact b.lt_of_ne (fun e => no ⟨i,h,e ▸ valid i⟩)
  let f : Fin L → D × Fin R := fun i => (x i,⟨rank i,lt i i.isLt⟩)
  obtain ⟨a,b,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simpa using long)
  have same : x a = x b := congrArg Prod.fst e
  have num : rank a = rank b := congrArg (fun z : D × Fin R => z.2.val) e
  have strict : ∀ i j, i < L → i < j → x i = x j → rank i < rank j :=
    fun i j l ij eq => Nat.le_findGreatest (lt i l) (extend_cut (valid i) ij eq)
  rcases lt_or_gt_of_ne ne with u|u
  · exact (strict a b a.isLt u same).ne num
  · exact (strict b a b.isLt u same.symm).ne num.symm

theorem shortening_trigger {M : Type} [Monoid M] [Finite M] {x : ℕ → M} {N R : ℕ}
    (h : InClass x N) (pos : 0 < R) (long : Nat.card M ^ 2 * R + 2 ≤ N) :
    ∃ (a : ℕ → ℕ) (f : M), 0 < a 0 ∧ a R < N ∧
      (∀ j < R, a j < a (j+1) ∧ interval x (a j) (a (j+1)) = f) ∧
      f*f = f ∧ Below f (interval x 0 N) ∧ Below (interval x 0 N) f := by
  let _ := Fintype.ofFinite M
  obtain ⟨i,il,b,endEq,inc,col⟩ := repeated_colour (fun j => colour x N (j+1)) R (N-1)
    (by simp [Nat.card_eq_fintype_card,pow_two] at long ⊢; omega)
  let a := fun j => b j + 1
  have step : ∀ j < R, a j < a (j+1) := fun j u => Nat.succ_lt_succ (inc j u)
  have last : a R < N := by unfold a; rw [endEq]; omega
  have bd : ∀ j ≤ R, a j < N := by
    intro j le
    suffices ∀ m, j ≤ m → m ≤ R → a j ≤ a m from (this R le le_rfl).trans_lt last
    intro m jm
    induction m,jm using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ m _ ih => exact fun u => (ih (by omega)).trans (step m u).le
  let z := colour x N (i+1)
  have same : ∀ j ≤ R, colour x N (a j) = z := col
  obtain ⟨ff,unique⟩ := cuts h (step 0 pos) (bd 1 pos).le (p := z.1) (q := z.2)
    (same 0 (Nat.zero_le _)) (same 1 pos)
  exact ⟨a,_,Nat.succ_pos _,last,fun j l => ⟨step j l,unique _ _ (step j l)
    (bd _ l).le (same j l.le) (same _ l)⟩,ff,
    factor_above h (step 0 pos) (bd 1 pos).le,factor_below x (step 0 pos).le (bd 1 pos).le⟩

end Parity
