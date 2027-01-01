module
public import Parity.ScanCosts

@[expose] public section
namespace Parity
set_option maxHeartbeats 1600000

def together (a : Bool) (p q : Prop) := if a then p ∧ q else p ∨ q

variable {Q : Type} {k : ℕ}

theorem quantify_congr {X : Type} {f g : X → Prop} (a : Bool)
    (h : ∀ x, f x ↔ g x) : quantifyScan a f ↔ quantifyScan a g := by
  rw [show f = g from funext fun x => propext (h x)]

theorem quantify_const {X : Type} (x : X) (a : Bool) (p : Prop) :
    quantifyScan a (fun _ : X => p) ↔ p := by
  cases a
  · exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨x,h⟩⟩
  · exact ⟨fun h => h x,fun h _ => h⟩

theorem quantify_lens (a : Bool) (f : Lens k → Prop) :
    quantifyScan a (fun x : Pick k => f x.1) ↔ quantifyScan a f := by
  cases a
  · exact ⟨fun ⟨s,h⟩ => ⟨s.1,h⟩,fun ⟨l,h⟩ => ⟨(l,false),h⟩⟩
  · exact ⟨fun h l => h (l,false),fun h s => h s.1⟩

theorem quantify_bits (a : Bool) (f : Bool → Prop) :
    quantifyScan a (fun x : Pick k => f x.2) ↔ together a (f false) (f true) := by
  cases a
  · refine ⟨?_,fun h => Or.elim h (fun v => ⟨(none,false),v⟩) (fun v => ⟨(none,true),v⟩)⟩
    rintro ⟨⟨l,b⟩,h⟩
    cases b
    · exact Or.inl h
    · exact Or.inr h
  · refine ⟨fun h => ⟨h (none,false),h (none,true)⟩,?_⟩
    rintro ⟨u,v⟩ ⟨l,b⟩
    cases b
    · exact u
    · exact v

def checkLens (a : Bool) (z : Flags k) (f : Fin k → Bool → Prop) : Lens k → Prop
  | none => a = true
  | some (r,b) => if b = seeFlag a (z r) then f r b else a = true

theorem combine_lenses (a : Bool) (z : Flags k) (f : Fin k → Bool → Prop)
    (g : Lens k → Prop) :
    quantifyScan a (fun l => together a (g l) (checkLens a z f l)) ↔
    together a (quantifyScan a g) (quantifyScan a (fun r => f r (seeFlag a (z r)))) := by
  cases a with
  | true =>
    constructor
    · intro h
      refine ⟨fun l => (h l).1,fun r => ?_⟩
      simpa only [checkLens,↓reduceIte] using (h (some (r,seeFlag true (z r)))).2
    · rintro ⟨h,v⟩ l
      refine ⟨h l,?_⟩
      rcases l with _|⟨r,b⟩
      · exact rfl
      simp only [checkLens]
      split
      · subst b; exact v _
      · trivial
  | false =>
    constructor
    · rintro ⟨l,u|v⟩
      · exact Or.inl ⟨l,u⟩
      rcases l with _|⟨r,b⟩
      · contradiction
      by_cases e : b = seeFlag false (z r)
      · subst b
        exact Or.inr ⟨r,by simpa only [checkLens,↓reduceIte] using v⟩
      · simp [checkLens,e] at v
    · rintro (⟨l,h⟩|⟨r,v⟩)
      · exact ⟨l,Or.inl h⟩
      refine ⟨some (r,seeFlag false (z r)),Or.inr ?_⟩
      simpa only [checkLens,↓reduceIte] using v

def checksAt (P : Program Q k) (a tag : Bool) (n : ℕ) (t : Tape k)
    (q : Q) (m : ℕ) (i j : Values k) :=
  quantifyScan a (fun l => canScan P a tag n t (scanning q l) (tally l m i j))

variable (P : Program Q k) (a tag : Bool) (n : ℕ) (t : Tape k)

theorem begin_scan :
    mixedLevel (oneTree P a tag) t n ↔
      (tag = false ∨ t [] = none) ∧
        checksAt P a tag n (descend t false) P.start 0 0 0 := by
  have e : ∀ l : Lens k, tally l 0 0 0 = 0 := by
    rintro (_|⟨r,b⟩) <;> simp [tally,twoCounts,funext_iff]
  rw [oneTree,stated_exact]
  change canScan P a tag n t none 0 ↔ _
  rw [scan_rule]
  simp only [scanMove,exists_const_iff,show Nonempty Bool from ⟨false⟩,true_and,checksAt,e]
  split
  · rename_i h
    simp only [idle_result,quantify_const ((none,false) : Pick k),Bool.false_eq_true]
    have : t [] ≠ none := by intro he; simp [he] at h
    simp_all
  · rename_i h
    have ht : tag = false ∨ t [] = none := by cases tag <;> simp_all
    rw [and_iff_right ht]
    simp only [scan_after P a tag n t 0 0 _ [] rfl]
    exact quantify_lens a (fun l => canScan P a tag n (descend t false) (scanning P.start l) 0)

theorem stop_scan (q : Q) (m : ℕ) (i j : Values k) (e : t [] = none) :
    checksAt P a tag n t q m i j ↔ m ≤ n ∧ (!a || P.event q) = true := by
  have sep (l : Lens k) :
      canScan P a tag n t (scanning q l) (tally l m i j) ↔
      (match l with
       | none => m ≤ n ∧ (!a || P.event q) = true
       | some _ => a = true) := by
    rw [scan_rule]
    rcases l with _|w
    · simp only [scanning,scanMove,e,quantify_const ((none,false) : Pick k),
        exists_const_iff,show Nonempty Bool from ⟨false⟩,true_and,scanAfter,result_exact]
      simp [execute,tally,pairTest,twoCounts]
    · simp only [scanning,scanMove,e,quantify_const ((none,false) : Pick k),
        exists_const_iff,show Nonempty Bool from ⟨false⟩,true_and,idle_result]
  rw [checksAt,quantify_congr a sep]
  cases a
  · constructor
    · rintro ⟨_|w,h⟩
      · exact h
      · contradiction
    · exact fun h => ⟨none,h⟩
  · refine ⟨fun h => h none,?_⟩
    rintro h (_|w)
    · exact h
    · exact rfl

end Parity
