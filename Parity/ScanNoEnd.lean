module
public import Parity.ScanStep

@[expose] public section
namespace Parity
set_option maxHeartbeats 1400000
variable {Q : Type} {k : ℕ}

def markAt (t : Tape k) : ℕ → Prop
  | 0 => t [] = none
  | d+1 => markAt (descend t false) d

def noMark (t : Tape k) := ∀ d, ¬markAt t d

def noExit (a : Bool) (x : Current (Option (Flags k)) (Phase Q k) 2) :=
  x.2.1 = resultOf (!a) ∨ noMark x.1 ∧ ∃ q, x.2.1 = scanning q none

theorem no_exit_step (P : Program Q k) (a tag : Bool) (n : ℕ)
    (x : Current (Option (Flags k)) (Phase Q k) 2) (h : noExit a x)
    (o : Pick k × Bool) (r : Opp k a) :
    ∃ y, (scanGame P a tag n).step x o r = some y ∧ noExit a y := by
  rcases x with ⟨t,p,v⟩
  simp only [scanGame,branchesOf,scanner]
  cases er : respond a o.1 r with
  | none =>
    have ha : a = false := by cases a <;> first | rfl | contradiction
    subst a
    exact ⟨_,rfl,Or.inl rfl⟩
  | some s =>
    rcases h with (e : p = _)|⟨hn,q,(e : p = _)⟩
    · subst p; exact ⟨_,rfl,Or.inl rfl⟩
    subst p
    obtain ⟨z,hz⟩ := Option.ne_none_iff_exists'.mp (show t [] ≠ none from hn 0)
    simp only [hz,scanning,scanMove,inspectFlag,Bool.and_false,Bool.false_eq_true,↓reduceIte,
      advanceScan]
    cases P.next q z with
    | none => exact ⟨_,rfl,Or.inl rfl⟩
    | some c =>
      exact ⟨_,rfl,Or.inr ⟨fun d => hn (d+1),c.1,rfl⟩⟩

theorem no_exit_color (P : Program Q k) (a tag : Bool) (n : ℕ)
    (x : Current (Option (Flags k)) (Phase Q k) 2) (h : noExit a x) :
    (scanGame P a tag n).color x = a.toNat := by
  rcases x with ⟨t,p,v⟩
  rcases h with (e : p = _)|⟨_,q,(e : p = _)⟩ <;> subst p <;> cases a <;> rfl

theorem no_end (P : Program Q k) (a tag : Bool) (n : ℕ) (t : Tape k) (h : noMark t)
    (q : Q) (m : ℕ) (i j : Values k) : checksAt P a tag n t q m i j ↔ a = false := by
  have d : noExit a (t,scanning q none,tally none m i j) := Or.inr ⟨h,q,rfl⟩
  cases a
  · refine ⟨fun _ => rfl,fun _ => ⟨none,?_⟩⟩
    exact good_region (scanGame P false tag n) (noExit false)
      (fun x v => ⟨no_exit_color P false tag n x v,((none,false),false),
        no_exit_step P false tag n x v _⟩) _ d
  · let : Nonempty (Opp k true) := ⟨mainReply true⟩
    refine ⟨fun w => False.elim (bad_region (scanGame P true tag n) (noExit true)
      ?_ _ d (w none)),fun w => by contradiction⟩
    intro x v
    refine ⟨no_exit_color P true tag n x v,fun o => ⟨mainReply true,fun y e => ?_⟩⟩
    obtain ⟨z,b,c⟩ := no_exit_step P true tag n x v o (mainReply true)
    rwa [Option.some.inj (e.symm.trans b)]

end Parity
