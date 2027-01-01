module
public import Parity.MixedBounds
public import Parity.TraceTests

@[expose] public section
namespace Parity
set_option maxHeartbeats 1200000

structure BranchGame (Z O R : Type) where
  color : Z → ℕ
  step : Z → O → R → Option Z

variable {Z O R : Type}

def branchPlay (A : BranchGame Z O R) (x : Z) (s : Runner O R) : List R → Option Z
  | [] => some x
  | r :: h => (branchPlay A x s h).bind fun y => A.step y (s h) r

def branchColor (A : BranchGame Z O R) (z : Option Z) := (z.map A.color).getD 1

def forcesBranch (A : BranchGame Z O R) (x : Z) (s : Runner O R) :=
  (∀ h, branchPlay A x s h ≠ none) ∧
  ∀ r : ℕ → R, Wins (fun i => branchColor A (branchPlay A x s (past r i)))

def branchWin (A : BranchGame Z O R) (x : Z) := ∃ s, forcesBranch A x s

def afterReply (s : Runner O R) (r : R) : Runner O R := fun h => s (h ++ [r])

theorem branch_tail (A : BranchGame Z O R) (x y : Z) (s : Runner O R)
    (r : R) (e : A.step x (s []) r = some y) (h : List R) :
    branchPlay A x s (h ++ [r]) = branchPlay A y (afterReply s r) h := by
  induction h with
  | nil => exact e
  | cons a l ih => rw [List.cons_append,branchPlay,branchPlay,ih]; rfl

theorem branch_suffix (A : BranchGame Z O R) (x y : Z) (s : Runner O R)
    (r : R) (e : A.step x (s []) r = some y)
    (u v : ℕ → R) (z : u 0 = r) (st : ∀ i, u (i+1) = v i) :
    Wins (fun i => branchColor A (branchPlay A x s (past u i))) ↔
      Wins (fun i => branchColor A (branchPlay A y (afterReply s r) (past v i))) := by
  have h : ∀ i, past u (i+1) = past v i ++ [r] := by
    intro i
    induction i with
    | zero => simp [past,z]
    | succ i ih => rw [past,st,ih,past]; rfl
  apply wins_tail 1
  rintro (_|i) l
  · omega
  simp only [h,branch_tail A x y s r e,Nat.add_sub_cancel]

theorem branch_rule (A : BranchGame Z O R) (x : Z) :
    branchWin A x ↔ ∃ o, ∀ r, ∃ y, A.step x o r = some y ∧ branchWin A y := by
  constructor
  · rintro ⟨s,h,w⟩
    refine ⟨s [],fun r => ?_⟩
    obtain ⟨y,e⟩ := Option.ne_none_iff_exists'.mp (h [r])
    change A.step x (s []) r = some y at e
    refine ⟨y,e,afterReply s r,fun l => ?_,fun v => ?_⟩
    · rw [← branch_tail A x y s r e]; exact h _
    exact (branch_suffix A x y s r e (fun i => Nat.casesOn i r v) v rfl (fun _ => rfl)).mp (w _)
  rintro ⟨o,good⟩
  choose y e u h using good
  let s : Runner O R := fun l => match l.reverse with
    | [] => o
    | a::as => u a as.reverse
  have eq : ∀ a, afterReply s a = u a := by
    intro a
    funext l
    simp [afterReply,s]
  refine ⟨s,?_,?_⟩
  · intro l
    induction l using List.reverseRec with
    | nil => simp [branchPlay]
    | append_singleton l a _ =>
      rw [branch_tail A x (y a) s a (e a),eq]
      exact (h a).1 _
  intro v
  rw [branch_suffix A x (y (v 0)) s (v 0) (e _) v (fun i => v (i+1)) rfl (fun _ => rfl),eq]
  exact (h _).2 _

theorem good_region (A : BranchGame Z O R) (D : Z → Prop)
    (h : ∀ x, D x → A.color x = 0 ∧ ∃ o, ∀ r, ∃ y, A.step x o r = some y ∧ D y)
    (x : Z) (a : D x) : branchWin A x := by
  classical
  obtain ⟨o₀,_⟩ := (h x a).2
  have chooseO : ∀ l : Option Z, ∃ o, ∀ z, l = some z → D z →
      ∀ r, ∃ y, A.step z o r = some y ∧ D y := by
    rintro (_|z)
    · exact ⟨o₀,by simp⟩
    by_cases v : D z
    · obtain ⟨o,f⟩ := (h z v).2
      exact ⟨o,fun z' e _ => Option.some.inj e ▸ f⟩
    exact ⟨o₀,by simp [v]⟩
  choose o ho using chooseO
  let run : List R → Option Z := List.rec (motive := fun _ => Option Z) (some x)
    (fun r _ v => v.bind (fun z => A.step z (o v) r))
  let s := o ∘ run
  have inv : ∀ l, branchPlay A x s l = run l ∧ ∃ z, run l = some z ∧ D z := by
    intro l
    induction l with
    | nil => exact ⟨rfl,_,rfl,a⟩
    | cons r l ih =>
      obtain ⟨eq,z,hz,v⟩ := ih
      rw [branchPlay,eq]
      refine ⟨rfl,?_⟩
      change ∃ y, (run l).bind (fun z => A.step z (o (run l)) r) = some y ∧ D y
      rw [hz]
      exact ho _ _ rfl v r
  have color : ∀ l, branchColor A (branchPlay A x s l) = 0 := by
    intro l
    obtain ⟨e,z,f,v⟩ := inv l
    rw [e,f]; exact (h z v).1
  refine ⟨s,fun l => ?_,fun r => ⟨0,rfl,⟨0,fun i _ => (color _).le⟩,
    fun j => ⟨j,le_rfl,color _⟩⟩⟩
  obtain ⟨e,z,f,_⟩ := inv l
  rw [e,f]; simp

end Parity
