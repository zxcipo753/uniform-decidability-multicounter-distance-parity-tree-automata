module
public import Parity.ErrorScanner
public import Parity.CutoffSearch

@[expose] public section
namespace Parity
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 65536
variable {Q : Type} {k : ℕ} (P : Program Q k)

def tagSet (k : ℕ) := {t : Tape k | t [] = none}

theorem nd_monotone (tag : Bool) (n m : ℕ) (le : n ≤ m) (t : Tape k)
    (h : mixedLevel (oneTree P false tag) t n) : mixedLevel (oneTree P false tag) t m := by
  rw [begin_scan] at h ⊢
  exact ⟨h.1,error_rises _ _ _ _ le h.2⟩

theorem nd_union (tag : Bool) (t : Tape k) :
    (∃ n, mixedLevel (oneTree P false tag) t n) ↔ tag = false ∨ t ∈ tagSet k := by
  simp only [begin_scan]
  constructor
  · exact fun ⟨_,h,_⟩ => h
  intro h
  by_cases test : ∃ d, markAt (descend t false) d
  · obtain ⟨d,e⟩ := test
    exact ⟨_,h,time_price P tag _ P.start 0 d 0 0 e⟩
  exact ⟨0,h,(no_end _ _ _ _ _ (not_exists.mp test) _ _ _ _).mpr rfl⟩

theorem nd_halt (tag : Bool) (n : ℕ) (halt : instruction P (computation P n) = none)
    (t : Tape k) (h : tag = false ∨ t ∈ tagSet k) :
    mixedLevel (oneTree P false tag) t n :=
  (begin_scan ..).mpr ⟨h,halt_price _ _ halt (totals_initial P) (Nat.zero_le _)⟩

theorem nd_escape (tag : Bool) (b : ℕ) (live : Live P (b+1)) :
    ∃ t, mixedLevel (oneTree P false tag) t (b+1) ∧ ¬mixedLevel (oneTree P false tag) t b := by
  refine ⟨wrapTape (traceTape P 0 (b+1)),(prefix_price P false tag _ _ live).mpr
    ⟨le_rfl,rfl⟩,fun h => ?_⟩
  exact Nat.not_succ_le_self b (((prefix_price P false tag _ _ live).mp h).1)

theorem uniform_reduction :
    (∀ n t, mixedLevel (oneTree P false false) t n → mixedLevel (oneTree P false false) t (n+1)) ∧
    (∀ t, ∃ n, mixedLevel (oneTree P false false) t n) ∧
    ((∃ b, ∀ t, mixedLevel (oneTree P false false) t b) ↔
      ∃ h, instruction P (computation P h) = none) := by
  refine ⟨fun n => nd_monotone P false n _ (Nat.le_succ n),
    fun t => (nd_union P false t).mpr (Or.inl rfl),?_⟩
  constructor
  · rintro ⟨b,h⟩
    by_contra bad
    push Not at bad
    obtain ⟨t,_,e⟩ := nd_escape P false b (fun j _ => bad j)
    exact e (h t)
  rintro ⟨n,halt⟩
  exact ⟨n,fun t => nd_halt P false n halt t (Or.inl rfl)⟩

def haltedProgram (k : ℕ) : Program Unit k :=
  ⟨(),fun _ => false,fun _ _ => none,fun _ _ _ _ h => by contradiction⟩

theorem tag_regular (k : ℕ) : RegularLanguage (tagSet k) := by
  let A := oneTree (haltedProgram k) false true
  let : Nonempty (Opp k false) := ⟨false⟩
  let : Fintype (Opp k false) := inferInstanceAs (Fintype Bool)
  have eq : tagSet k = domain (saturate A 0) := by
    ext t
    change t ∈ tagSet k ↔ D (saturate A 0) t 0
    rw [saturation_exact]
    refine ⟨fun h => nd_halt (haltedProgram k) true 0 rfl t (Or.inr h),fun h => ?_⟩
    exact ((nd_union (haltedProgram k) true t).mp ⟨0,h⟩).resolve_left (Ne.symm Bool.false_ne_true)
  rw [eq]
  exact domain_regular _

theorem tag_reduction :
    (∀ n t, mixedLevel (oneTree P false true) t n → mixedLevel (oneTree P false true) t (n+1)) ∧
    RegularLanguage (tagSet k) ∧ (∃ t, t ∈ tagSet k) ∧ (∃ t, t ∉ tagSet k) ∧
    (∀ t, (∃ n, mixedLevel (oneTree P false true) t n) ↔ t ∈ tagSet k) ∧
    ((∃ b, ∀ m ≥ b, ∀ t, mixedLevel (oneTree P false true) t m ↔
          mixedLevel (oneTree P false true) t b) ↔
      ∃ h, instruction P (computation P h) = none) := by
  have eq (t : Tape k) := (nd_union P true t).trans (or_iff_right (Ne.symm Bool.false_ne_true))
  refine ⟨fun n => nd_monotone P true n _ (Nat.le_succ n),tag_regular k,⟨fun _ => none,rfl⟩,
    ⟨fun _ => some (fun _ => true),fun h => by contradiction⟩,eq,?_⟩
  constructor
  · rintro ⟨b,h⟩
    by_contra bad
    push Not at bad
    obtain ⟨t,u,e⟩ := nd_escape P true b (fun j _ => bad j)
    exact e ((h _ (Nat.le_succ b) t).mp u)
  rintro ⟨n,halt⟩
  exact ⟨n,fun m l t => ⟨fun w => nd_halt P true n halt t (Or.inr ((eq t).mp ⟨_,w⟩)),
    nd_monotone P true _ _ l t⟩⟩

end Parity
