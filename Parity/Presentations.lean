module
public import Parity.UniformReports
public import Parity.Domination
public import Parity.LeastCutoff

@[expose] public section
namespace Parity
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 16384

variable {S Q O R Z U V : Type} {k d n m : ℕ}

-- Ordered checked levels are increasing for B, decreasing for the strict S test.
theorem ordered_mono (A : Mixed S Q O R k d) (u : Bool) (t : Tree S)
    (le : if u then m ≤ n else n ≤ m) :
    mixedLevel (unitSign u A) t n → mixedLevel (unitSign u A) t m := by
  let C := unitSign u A
  have test : ∀ (v : Values k) l y, execute C.upper n v l = some y →
      execute C.upper m v l = some y := by
    intro v l
    induction l generalizing v with
    | nil => exact fun _ h => h
    | cons a l ih =>
      cases a with
      | inl a => exact ih _
      | inr i =>
        intro y
        rw [execute,execute]
        split
        · rename_i ok
          have pass : decide (v i ≤ m) = C.upper i := by
            cases u <;> simp [C,unitSign] at le ok ⊢ <;> omega
          rw [ite_eq_left pass]
          exact ih _ _
        simp
  rintro ⟨s,win,bd⟩
  refine ⟨s,win,fun h => ?_⟩
  have eq : amounts C t s m h = amounts C t s n h := by
    induction h with
    | nil => rfl
    | cons r h ih =>
      rw [amounts_cons,ih,amounts_cons]
      cases e : amounts C t s n h with
      | none => rfl
      | some v =>
        simp only [Option.bind_some]
        have good := bd (r::h)
        rw [amounts_cons] at good
        -- Use the successful predecessor before transporting its final vector.
        rw [e] at good
        simp only [Option.bind_some] at good
        cases a : execute C.upper n v (instructions C t s h r) with
        | none => exact (good a).elim
        | some y => exact test _ _ _ a
  rw [eq]
  exact bd h

-- This package carries only finite table data and effective enumeration instances.
structure FiniteAut (S : Type) where
  states : Type
  offers : Type
  replies : Type
  counters : ℕ
  top : ℕ
  [fs : Fintype states]
  [fo : Fintype offers]
  [fr : Fintype replies]
  [ds : DecidableEq states]
  [do' : DecidableEq offers]
  [dr : DecidableEq replies]
  [no : Nonempty offers]
  [nr : Nonempty replies]
  aut : TreeAut S states offers replies counters top

attribute [instance] FiniteAut.fs FiniteAut.fo FiniteAut.fr FiniteAut.ds FiniteAut.do'
  FiniteAut.dr FiniteAut.no FiniteAut.nr

inductive Presentation (S Q O R : Type) (k d : ℕ)
  | allValues (A : TreeAut S Q O R k d)
  | checked (A : Mixed S Q O R k d)
  | dualS (A : Mixed S Q O R k d)

def sublevel : Presentation S Q O R k d → Tree S → ℕ → Prop
  | .allValues A => D A
  | .checked A => mixedLevel (unitSign false A)
  | .dualS A => fun t n => ¬ mixedLevel (unitSign true A) t n

theorem sublevel_mono (P : Presentation S Q O R k d) (t : Tree S) (le : n ≤ m) :
    sublevel P t n → sublevel P t m := by
  cases P with
  | allValues A => exact fun h => level_mono h le
  | checked A => exact ordered_mono A false t le
  | dualS A => exact mt (ordered_mono A true t le)

variable [Fintype Q] [DecidableEq Q] [Fintype O] [DecidableEq O] [Nonempty O]
  [Fintype R] [DecidableEq R] [Nonempty R]

def bundleAut (A : TreeAut S Q O R k d) : FiniteAut S :=
  {states := Q, offers := O, replies := R, counters := k, top := d, aut := A}

def chargeAut : Presentation S Q O R k d → FiniteAut S
  | .allValues A => bundleAut A
  | .checked A => bundleAut (accountAut false A)
  | .dualS A => bundleAut (accountAut true (changePlayers A))

def exactLevel : Presentation S Q O R k d → ℕ → FiniteAut S
  | .allValues A, _ => bundleAut A
  | .checked A, n => bundleAut (saturate (unitSign false A) n)
  | .dualS A, n => bundleAut (flipAut (saturate (unitSign true A) n))

theorem exact_level (P : Presentation S Q O R k d) (t : Tree S) (n : ℕ) :
    D (exactLevel P n).aut t n ↔ sublevel P t n := by
  cases P with
  | allValues A => exact Iff.rfl
  | checked A => exact saturation_exact _ _ _ _
  | dualS A =>
    have eq := dual_level (unitSign true A) t n
    refine ⟨fun ⟨s,w,_⟩ => eq.mp ⟨s,w,fun _ i => Fin.elim0 i⟩,fun h => ?_⟩
    exact level_mono (eq.mpr h) (Nat.zero_le n)

theorem charge_lower (P : Presentation S Q O R k d) (t : Tree S) (n : ℕ) :
    sublevel P t n → D (chargeAut P).aut t n := by
  cases P with
  | allValues A => exact id
  | checked A =>
    intro v
    apply mark_on false A t n
    rw [signed_upper,saturation_exact]
    exact v
  | dualS A =>
    intro v
    apply mark_on true (changePlayers A) t n
    rw [signed_lower,dual_level]
    exact v

variable [Fintype S]

def raisedCap : Presentation S Q O R k d → ℕ → ℕ
  | .allValues _ => id
  | .checked A => reportCap A
  | .dualS A => reportCap (changePlayers A)

theorem charge_upper (P : Presentation S Q O R k d) (t : Tree S) (n : ℕ) :
    D (chargeAut P).aut t n → sublevel P t (raisedCap P n) := by
  cases P with
  | allValues A => exact id
  | checked A =>
    have h := unmark false A t n
    rw [signed_upper,saturation_exact] at h
    exact h
  | dualS A =>
    have h := unmark true (changePlayers A) t n
    rw [signed_lower,dual_level] at h
    exact h

end Parity
