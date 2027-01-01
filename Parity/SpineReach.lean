module
public import Parity.MixedBounds

@[expose] public section
namespace Parity

structure Spine (S Q O : Type) (k : ℕ) where
  start : Q
  upper : Fin k → Bool
  move : S → Q → O → Option Q × List (Command k)

variable {S Q O : Type} {k : ℕ}

def down (i : ℕ) := List.replicate i false

def onSpine (B : Spine S Q O k) : Mixed S (Option Q) O Bool k 1 :=
  ⟨some B.start,B.upper,fun a q o r =>
    match q with
    | none => (r,none,0,[])
    | some x =>
      if r then (r,none,1,[]) else
        let e := B.move a x o
        (r,e.1,1,e.2)⟩

inductive Arrives (B : Spine S Q O k) (w : ℕ → S) (n : ℕ) :
    ℕ → Option Q → Values k → Prop
  | done {i v} : Arrives B w n i none v
  | step {i q v y} (o : O) :
      execute B.upper n v (B.move (w i) q o).2 = some y →
      Arrives B w n (i+1) (B.move (w i) q o).1 y →
      Arrives B w n i (some q) v

def atDepth (B : Spine S Q O k) (t : Tree S) (s : Runner O Bool) (i : ℕ) :=
  (location (mixedPlain (onSpine B)) t s (down i)).2

theorem spine_node (B : Spine S Q O k) (t : Tree S) (s : Runner O Bool) (h : List Bool) :
    (location (mixedPlain (onSpine B)) t s h).1 = h := by
  induction h with
  | nil => rfl
  | cons r h ih =>
    rw [location]
    cases (location (mixedPlain (onSpine B)) t s h).2 <;> cases r <;>
      exact congrArg (List.cons _) ih

theorem spine_step (B : Spine S Q O k) (t : Tree S) (s : Runner O Bool) (n i : ℕ)
    (q : Q) (v : Values k) (atQ : atDepth B t s i = some q)
    (atV : amounts (onSpine B) t s n (down i) = some v) :
    let e := B.move (t (down i)) q (s (down i))
    atDepth B t s (i+1) = e.1 ∧
      amounts (onSpine B) t s n (down (i+1)) = execute B.upper n v e.2 := by
  unfold atDepth at *
  rw [show down (i+1) = false :: down i from List.replicate_succ,location,amounts_cons,atV]
  simp only [instructions,spine_node,atQ]
  exact ⟨rfl,rfl⟩

theorem spine_prefix (B : Spine S Q O k) (t : Tree S) (s z : Runner O Bool)
    (n i : ℕ) (agree : ∀ j < i, s (down j) = z (down j)) :
    atDepth B t s i = atDepth B t z i ∧
      amounts (onSpine B) t s n (down i) = amounts (onSpine B) t z n (down i) := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    obtain ⟨x,y⟩ := ih (fun j h => agree j (by omega))
    unfold atDepth at *
    rw [show down (i+1) = false :: down i from List.replicate_succ,location,location,
      amounts_cons,amounts_cons]
    simp only [instructions,spine_node,x,y,agree i (by omega),and_self]

theorem arrive_runner (B : Spine S Q O k) (t : Tree S) (n i : ℕ) (q : Option Q) (v : Values k)
    (path : Arrives B (t ∘ down) n i q v) (s : Runner O Bool)
    (atQ : atDepth B t s i = q) (atV : amounts (onSpine B) t s n (down i) = some v) :
    ∃ z : Runner O Bool, ∃ j y, atDepth B t z j = none ∧
      amounts (onSpine B) t z n (down j) = some y := by
  induction path generalizing s with
  | done => exact ⟨s,_,_,atQ,atV⟩
  | @step i q v y o up _ ih =>
    let z : Runner O Bool := fun l => if l.length = i then o else s l
    have same := spine_prefix B t z s n i (fun j h => by simp [z,down,h.ne])
    obtain ⟨a,b⟩ := spine_step B t z n i q v (same.1.trans atQ) (same.2.trans atV)
    have f : z (down i) = o := by simp [z,down]
    rw [f] at a b
    exact ih z a (b.trans up)

theorem runner_arrive (B : Spine S Q O k) (t : Tree S) (n : ℕ) (s : Runner O Bool)
    (safe : ∀ h, amounts (onSpine B) t s n h ≠ none) (j : ℕ) (endOk : atDepth B t s j = none) :
    Arrives B (t ∘ down) n 0 (some B.start) 0 := by
  have h : ∀ i ≤ j, ∀ v, amounts (onSpine B) t s n (down i) = some v →
      Arrives B (t ∘ down) n i (atDepth B t s i) v := by
    intro i le
    induction le using Nat.decreasingInduction with
    | self => rw [endOk]; exact fun _ _ => .done
    | of_succ i _ ih =>
      intro v eq
      cases a : atDepth B t s i with
      | none => exact .done
      | some q =>
        obtain ⟨x,y⟩ := spine_step B t s n i q v a eq
        obtain ⟨z,c⟩ := Option.ne_none_iff_exists'.mp (safe (down (i+1)))
        exact .step (s (down i)) (y.symm.trans c) (x ▸ ih z c)
  exact h 0 (Nat.zero_le _) _ rfl

end Parity
