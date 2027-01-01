module
public import Parity.OneScanner

@[expose] public section
namespace Parity
set_option maxHeartbeats 1400000

def quantifyScan {X : Type} (a : Bool) (f : X → Prop) : Prop :=
  if a then ∀ x, f x else ∃ x, f x

variable {Q : Type} {k : ℕ}
variable (P : Program Q k) (a tag : Bool) (n : ℕ) (t : Tape k)

def scanAfter (v : Values 2) (d : Phase Q k × List (Command 2)) :=
  ∃ w, execute pairTest n v d.2 = some w ∧ canScan P a tag n (descend t false) d.1 w

theorem scan_rule (p : Phase Q k) (v : Values 2) :
    canScan P a tag n t p v ↔
    ∃ delay, quantifyScan a (fun s =>
      scanAfter P a tag n t v (scanMove P a tag (t []) s delay p)) := by
  rw [canScan,branch_rule]
  have step (o : Pick k × Bool) (r : Opp k a) :
      (∃ y, (scanGame P a tag n).step (t,p,v) o r = some y ∧
          branchWin (scanGame P a tag n) y) ↔
        (∀ s, respond a o.1 r = some s →
          scanAfter P a tag n t v (scanMove P a tag (t []) s o.2 p)) := by
    simp only [scanGame,branchesOf,scanner]
    cases respond a o.1 r with
    | none =>
      simp only [execute,Option.map_some,reduceCtorEq,false_implies,implies_true]
      exact iff_true_intro ⟨_,rfl,(result_exact P a tag n (descend t true) v true).mpr rfl⟩
    | some s =>
      simp only [Option.map_eq_some_iff,Option.some.injEq,forall_eq']
      constructor
      · rintro ⟨_,⟨w,e,rfl⟩,h⟩
        exact ⟨w,e,h⟩
      · rintro ⟨w,e,h⟩
        exact ⟨_,⟨w,e,rfl⟩,h⟩
  simp only [step]
  cases a with
  | true =>
    constructor
    · rintro ⟨o,h⟩
      exact ⟨o.2,fun s => h s s rfl⟩
    · rintro ⟨d,h⟩
      refine ⟨((none,false),d),fun r s e => ?_⟩
      have eq : (r : Pick k) = s := Option.some.inj e
      exact eq ▸ h r
  | false =>
    constructor
    · rintro ⟨o,h⟩
      exact ⟨o.2,o.1,h false o.1 rfl⟩
    · rintro ⟨d,s,h⟩
      refine ⟨(s,d),fun r i e => ?_⟩
      change Bool at r
      cases r
      · have eq : s = i := Option.some.inj e
        exact eq ▸ h
      · contradiction

theorem scan_after (v w : Values 2) (p : Phase Q k) (c : List (Command 2))
    (eq : execute pairTest n v c = some w) :
    scanAfter P a tag n t v (p,c) ↔ canScan P a tag n (descend t false) p w := by
  simp [scanAfter,eq]

theorem idle_result (v : Values 2) (b : Bool) :
    scanAfter P a tag n t v (resultOf b,[]) ↔ b = true := by
  rw [scan_after P a tag n t v v _ _ rfl,result_exact]

theorem lift_both (x y : ℕ) :
    execute pairTest n (twoCounts x y) bothUp = some (twoCounts (x+1) (y+1)) := by
  apply congrArg some
  funext i
  rcases i with ⟨_|_|i,h⟩ <;> first | rfl | omega

theorem end_check (x y : ℕ) (b : Bool) :
    execute pairTest n (twoCounts x y) (testNow b) ≠ none ↔
      x ≤ n ∧ n < y + b.toNat := by
  cases b <;>
    simp [testNow,execute,act,twoCounts,pairTest]

theorem delay_step (x y : ℕ) (b : Bool) :
    canScan P a tag n t (waiting b) (twoCounts x y) ↔
      (x ≤ n ∧ n < y + b.toNat) ∨
      canScan P a tag n (descend t false) (waiting b) (twoCounts (x+1) (y+1)) := by
  have h :
      scanAfter P a tag n t (twoCounts x y) (resultOf true,testNow b) ↔
        x ≤ n ∧ n < y + b.toNat := by
    simp only [scanAfter,result_exact,eq_self,and_true,← Option.ne_none_iff_exists',end_check]
  rw [scan_rule]
  let : Nonempty (Pick k) := ⟨(none,false)⟩
  simp only [Bool.exists_bool,waiting,scanMove,quantifyScan,Bool.false_eq_true,
    ↓reduceIte,exists_const_iff,h,scan_after P a tag n t _ _ _ _ (lift_both n x y)]
  cases a <;> simp [show Nonempty (Lens k) from ⟨none⟩,show Nonempty Bool from ⟨false⟩]

end Parity
