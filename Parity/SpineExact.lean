module
public import Parity.SpineReach

@[expose] public section
namespace Parity
variable {S Q O : Type} {k : ℕ}

theorem spine_exit (B : Spine S Q O k) (t : Tree S) (s : Runner O Bool) (n : ℕ)
    (h : List Bool) (r : Bool) (off : r = true ∨
      (location (mixedPlain (onSpine B)) t s h).2 = none) :
    (location (mixedPlain (onSpine B)) t s (r::h)).2 = none ∧
    amounts (onSpine B) t s n (r::h) = amounts (onSpine B) t s n h := by
  rw [location,amounts_cons]
  simp only [instructions]
  cases e : (location (mixedPlain (onSpine B)) t s h).2 with
  | none =>
    cases amounts (onSpine B) t s n h <;> exact ⟨rfl,rfl⟩
  | some q =>
    obtain rfl := off.resolve_right (by rw [e]; simp)
    cases amounts (onSpine B) t s n h <;> exact ⟨rfl,rfl⟩

theorem spine_exact [Nonempty O] (B : Spine S Q O k) (t : Tree S) (n : ℕ) :
    mixedLevel (onSpine B) t n ↔ Arrives B (t ∘ down) n 0 (some B.start) 0 := by
  let A := mixedPlain (onSpine B)
  constructor
  · rintro ⟨s,win,safe⟩
    by_cases hit : ∃ i, atDepth B t s i = none
    · obtain ⟨i,eq⟩ := hit
      exact runner_arrive B t n s safe i eq
    let r : ℕ → Bool := fun _ => false
    have p : ∀ i, past r i = down i := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih => rw [past,ih]; exact List.replicate_succ.symm
    obtain ⟨v,e,_,inf⟩ := win r
    obtain ⟨i,_,b⟩ := inf 0
    simp only [p,edge] at b
    cases q : (location A t s (down i)).2 with
    | none => exact (hit ⟨i,q⟩).elim
    | some z =>
      unfold A at q
      simp only [q] at b
      change 1 = v at b
      omega
  intro path
  obtain ⟨o⟩ := ‹Nonempty O›
  obtain ⟨s,j,y,hj,eq⟩ := arrive_runner B t n _ _ _ path (fun _ => o) rfl rfl
  have safe : ∀ i, amounts (onSpine B) t s n (down i) ≠ none ∧
      (j ≤ i → atDepth B t s i = none) := by
    intro i
    rcases le_total j i with h|h
    · induction i,h using Nat.le_induction with
      | base => exact ⟨by rw [eq]; simp,fun _ => hj⟩
      | succ i lo ih =>
        obtain ⟨a,b⟩ := spine_exit B t s n (down i) false (.inr (ih.2 lo))
        unfold atDepth
        rw [show down (i+1) = false :: down i from List.replicate_succ]
        exact ⟨fun bad => ih.1 (b.symm.trans bad),fun _ => a⟩
    induction h using Nat.decreasingInduction with
    | self => exact ⟨by rw [eq]; simp,fun _ => hj⟩
    | of_succ i lt ih =>
      refine ⟨fun bad => ih.1 ?_,fun l => (Nat.not_le_of_lt lt l).elim⟩
      rw [show down (i+1) = false :: down i from List.replicate_succ,amounts_cons,bad]; rfl
  have branches : ∀ h, amounts (onSpine B) t s n h ≠ none ∧
      ((location A t s h).2 = none ∨ h = down h.length) := by
    intro h
    induction h with
    | nil => exact ⟨(safe 0).1,.inr rfl⟩
    | cons r h ih =>
      by_cases e : r = true ∨ (location A t s h).2 = none
      · obtain ⟨a,b⟩ := spine_exit B t s n h r e
        exact ⟨fun bad => ih.1 (b.symm.trans bad),.inl a⟩
      push Not at e
      have p := ih.2.resolve_left e.2
      have z : r::h = down (r::h).length := by
        rw [List.length_cons,show down (h.length+1) = false::down h.length from List.replicate_succ]
        exact congrArg₂ List.cons (Bool.eq_false_iff.mpr e.1) p
      exact ⟨by rw [z]; exact (safe _).1,.inr z⟩
  refine ⟨s,fun r => ?_,fun h => (branches h).1⟩
  have tail : ∀ i ≥ j, (edge A t s (past r i) (r i)).2.2.1.val = 0 := by
    intro i le
    have e : (location A t s (past r i)).2 = none := by
      rcases (branches (past r i)).2 with h|h
      · exact h
      have len : (past r i).length = i := by
        clear h le
        induction i with
        | zero => rfl
        | succ i ih => rw [past,List.length_cons]; omega
      rw [len] at h
      rw [h]
      exact (safe i).2 le
    rw [edge]
    simp only [e]
    rfl
  exact ⟨0,rfl,⟨j,fun i l => (tail i l).le⟩,fun b =>
    ⟨max b j,le_max_left _ _,tail _ (le_max_right _ _)⟩⟩

end Parity
