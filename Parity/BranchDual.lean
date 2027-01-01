module
public import Parity.BranchGame

@[expose] public section
namespace Parity
set_option maxHeartbeats 1600000
variable {Z S Q O R : Type} {k : ℕ}

theorem bad_region [Nonempty R] (A : BranchGame Z O R) (D : Z → Prop)
    (h : ∀ x, D x → A.color x = 1 ∧ ∀ o, ∃ r, ∀ y, A.step x o r = some y → D y)
    (x : Z) (a : D x) : ¬ branchWin A x := by
  classical
  rintro ⟨s,safe,good⟩
  have responses : ∀ l, ∃ r : R, ∀ z, branchPlay A x s l = some z → D z →
      ∀ y, A.step z (s l) r = some y → D y := by
    intro l
    cases branchPlay A x s l with
    | none => exact ⟨Classical.ofNonempty,by simp⟩
    | some z =>
      by_cases v : D z
      · obtain ⟨r,f⟩ := (h z v).2 (s l)
        exact ⟨r,fun z' e _ => Option.some.inj e ▸ f⟩
      exact ⟨Classical.ofNonempty,by simp [v]⟩
  choose f hf using responses
  let l : ℕ → List R := Nat.rec [] (fun _ u => f u :: u)
  let r := f ∘ l
  have p : ∀ i, past r i = l i := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [past,ih]; rfl
  have inv : ∀ i, ∃ z, branchPlay A x s (l i) = some z ∧ D z := by
    intro i
    induction i with
    | zero => exact ⟨x,rfl,a⟩
    | succ i ih =>
      obtain ⟨z,e,v⟩ := ih
      obtain ⟨y,b⟩ := Option.ne_none_iff_exists'.mp (safe (f (l i) :: l i))
      refine ⟨y,b,hf _ z e v y ?_⟩
      rw [branchPlay,e] at b
      exact b
  obtain ⟨v,ev,_,inf⟩ := good r
  obtain ⟨i,_,e⟩ := inf 0
  obtain ⟨z,b,d⟩ := inv i
  simp only [p,b,branchColor,Option.map_some,Option.getD_some,(h z d).1] at e
  omega

def descend (t : Tree S) (b : Bool) : Tree S := fun l => t (l ++ [b])

structure StateGame (S Q O R : Type) (k : ℕ) where
  initial : Q
  sign : Fin k → Bool
  col : Q → Fin 2
  play : S → Q → O → R → Bool × Q × List (Command k)

def stated (A : StateGame S Q O R k) : Mixed S Q O R k 1 :=
  ⟨A.initial,A.sign,fun a q o r =>
    let e := A.play a q o r
    (e.1,e.2.1,A.col q,e.2.2)⟩

abbrev Current (S Q : Type) (k : ℕ) := Tree S × Q × Values k

def branchesOf (A : StateGame S Q O R k) (n : ℕ) : BranchGame (Current S Q k) O R :=
  ⟨fun x => (A.col x.2.1).val,fun x o r =>
    let e := A.play (x.1 []) x.2.1 o r
    (execute A.sign n x.2.2 e.2.2).map (fun v => (descend x.1 e.1,e.2.1,v))⟩

theorem descend_append (t : Tree S) (h : List Bool) (b : Bool) :
    descend (fun l => t (l ++ h)) b = fun l => t (l ++ b::h) := by
  funext l
  simp [descend]

theorem stated_path (A : StateGame S Q O R k) (n : ℕ) (t : Tree S) (s : Runner O R)
    (l : List R) :
    let b := location (mixedPlain (stated A)) t s l
    branchPlay (branchesOf A n) (t,A.initial,0) s l =
      (amounts (stated A) t s n l).map (fun v => (fun h => t (h ++ b.1),b.2,v)) := by
  induction l with
  | nil => simp [branchPlay,amounts_nil,location,mixedPlain,stated]
  | cons r l ih =>
    dsimp only at *
    rw [branchPlay,ih,amounts_cons,location]
    cases amounts (stated A) t s n l with
    | none => rfl
    | some v =>
      simp only [Option.map_some,Option.bind_some,branchesOf,descend_append,instructions,List.nil_append]
      rfl

theorem stated_exact (A : StateGame S Q O R k) (n : ℕ) (t : Tree S) :
    mixedLevel (stated A) t n ↔ branchWin (branchesOf A n) (t,A.initial,0) := by
  apply exists_congr
  intro s
  have safe : (∀ h, branchPlay (branchesOf A n) (t,A.initial,0) s h ≠ none) ↔
      ∀ h, amounts (stated A) t s n h ≠ none := by
    simp only [stated_path,ne_eq,Option.map_eq_none_iff]
  rw [forcesBranch,safe,and_comm]
  refine and_congr_right fun good => ?_
  have eq : ∀ l r, (edge (mixedPlain (stated A)) t s l r).2.2.1.val =
      branchColor (branchesOf A n) (branchPlay (branchesOf A n) (t,A.initial,0) s l) := by
    intro l r
    obtain ⟨v,e⟩ := Option.ne_none_iff_exists'.mp (good l)
    rw [stated_path,e]
    rfl
  simp only [Accept,eq]

end Parity
