module
public import Parity.Inclusion
public import Parity.Intersection

@[expose] public section
namespace Parity
variable {S Z U V : Type} {k d n : ℕ}

def idleSink (a : Bool) : Bool × Option Z × Fin (d+1) × (Fin k → Fin 3) :=
  (a,none,0,fun _ => 0)

def padRight (A : TreeAut S Z U V k d) : TreeAut S (Option Z) U (V ⊕ Bool) k d :=
  ⟨some A.start,fun s z o v =>
    match v with
    | .inr a => idleSink a
    | .inl r =>
      match z with
      | none => idleSink false
      | some q =>
        let e := A.next s q o r
        (e.1,some e.2.1,e.2.2)⟩

theorem pad_total (A : TreeAut S Z U V k d) : Padded (padRight A) :=
  fun _ _ _ b => ⟨.inr b,rfl⟩

theorem restrict_pad (A : TreeAut S Z U V k d) (t : Tree S) (n : ℕ)
    (ok : D (padRight A) t n) : D A t n := by
  obtain ⟨s,good,cap'⟩ := ok
  let f : V → V ⊕ Bool := Sum.inl
  let g := fun l : List V => s (l.map f)
  have eq : ∀ h, location (padRight A) t s (h.map f) =
      ((location A t g h).1,some (location A t g h).2) ∧
      total (padRight A) t s (h.map f) = total A t g h := by
    intro h
    induction h with
    | nil => exact ⟨rfl,rfl⟩
    | cons r h ih =>
      rw [List.map_cons,location,location,total,total,edge,edge,ih.1,ih.2]
      exact ⟨rfl,rfl⟩
  refine ⟨g,fun u => ?_,fun h j => by rw [← (eq h).2]; exact cap' _ j⟩
  apply (wins_congr (p := fun i => (edge (padRight A) t s (past (f ∘ u) i)
    (f (u i))).2.2.1.val) 0 _).mp (good (f ∘ u))
  intro i _
  rw [← past_map,edge,(eq _).1]; rfl

theorem tolerate_pad [Nonempty V] (A : TreeAut S Z U V k d) (t : Tree S) (n : ℕ)
    (ok : D A t n) : D (padRight A) t n := by
  obtain ⟨s,good,cap'⟩ := ok
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let f : V ⊕ Bool → V := Sum.elim id (fun _ => v₀)
  let g := fun l : List (V ⊕ Bool) => s (l.map f)
  let p := location (padRight A) t g
  let z := total (padRight A) t g
  have stop : ∀ h r, (p h).2 = none →
      (p (r::h)).2 = none ∧ (edge (padRight A) t g h r).2.2.1.val = 0 ∧ z (r::h) = z h := by
    intro h r e
    unfold p at e
    unfold p z
    rw [location,total,edge,e]
    cases r <;> exact ⟨rfl,rfl,rfl⟩
  have inv : ∀ h, (∀ i, z h i ≤ n) ∧ ((p h).2 ≠ none →
      p h = ((location A t s (h.map f)).1,some (location A t s (h.map f)).2) ∧
        z h = total A t s (h.map f)) := by
    intro h
    induction h with
    | nil => exact ⟨fun _ => Nat.zero_le _,fun _ => ⟨rfl,rfl⟩⟩
    | cons r h ih =>
      by_cases e : (p h).2 = none
      · exact ⟨fun i => by rw [(stop _ r e).2.2]; exact ih.1 i,
          fun ne => (ne (stop _ _ e).1).elim⟩
      obtain ⟨a,b⟩ := ih.2 e
      cases r with
      | inr dir => exact ⟨ih.1,fun ne => (ne rfl).elim⟩
      | inl v =>
        unfold p at a
        unfold z at b
        unfold p z
        rw [List.map_cons,total,location,edge,a,b,location,total]
        exact ⟨cap' (v::h.map f),fun _ => ⟨rfl,rfl⟩⟩
  refine ⟨g,fun u => ?_,fun h => (inv h).1⟩
  by_cases hit : ∃ i, (p (past u i)).2 = none
  · obtain ⟨i,e⟩ := hit
    have tailEq : ∀ j ≥ i, (p (past u j)).2 = none := by
      intro j l
      induction j,l using Nat.le_induction with
      | base => exact e
      | succ j _ ih => exact (stop _ _ ih).1
    have col := fun j l => (stop _ (u j) (tailEq j l)).2.1
    exact ⟨0,rfl,⟨i,fun j l => (col j l).le⟩,fun b =>
      ⟨max i b,le_max_right _ _,col _ (le_max_left _ _)⟩⟩
  apply (wins_congr (q := fun i => (edge A t s (past (f ∘ u) i) (f (u i))).2.2.1.val) 0 _).mpr
    (good (f ∘ u))
  intro i _
  have e := (inv (past u i)).2 (fun h => hit ⟨i,h⟩)
  unfold p at e
  rw [← past_map,edge,e.1]
  cases h : u i with
  | inl => rfl
  | inr => exact (hit ⟨i+1,by rw [past,h]; rfl⟩).elim

theorem pad_exact [Nonempty V] (A : TreeAut S Z U V k d) (t : Tree S) (n : ℕ) :
    D (padRight A) t n ↔ D A t n := ⟨restrict_pad A t n,tolerate_pad A t n⟩

end Parity
