module
public import Parity.Moves

@[expose] public section
namespace Parity

-- X includes the current reset register. A names the underlying
-- offer with the chosen inner ticks. The outer tick remains separate.
structure Arena (X A R : Type) where
  offer : X → A → Prop
  cmd : A → Cmd
  ok : X → A → R → Prop
  dest : X → A → R → Option X
  priority : X → A → R → ℕ
  mark : X → A → R → ℕ

abbrev Table (X A R I : Type) := X → I → A → Bool → R × I

structure State (X I : Type) where
  point : X
  slot : I
  counts : Counts

abbrev Rank := Ordinal.{0}
variable {X A R I : Type} {E : Arena X A R} {N b n a e : ℕ}
  {T : Table X A R I} {V : State X I → Prop} {c z : State X I}
  {u : A} {t : Bool} {p : ℕ} {m : Option ℕ}

def enabled (E : Arena X A R) (N : ℕ) (c : State X I) (u : A) (t : Bool) :=
  E.offer c.point u ∧ Can N c.counts t (E.cmd u)

def ans (T : Table X A R I) (c : State X I) (u : A) (t : Bool) := T c.point c.slot u t

def nextState (E : Arena X A R) (T : Table X A R I) (c : State X I) (u : A) (t : Bool) (y : X) :
    State X I := ⟨y,(ans T c u t).2,go c.counts t (E.cmd u)⟩

def resetMark (E : Arena X A R) (x : X) (u : A) (r : R) : Option ℕ :=
  match E.cmd u with
  | .reset => some (E.mark x u r)
  | _ => none

def Edge (E : Arena X A R) (N : ℕ) (T : Table X A R I) (V : State X I → Prop)
    (c z : State X I) (p : ℕ) (m : Option ℕ) :=
  V c ∧ ∃ u t y, enabled E N c u t ∧
    E.dest c.point u (ans T c u t).1 = some y ∧ z = nextState E T c u t y ∧
    p = E.priority c.point u (ans T c u t).1 ∧ m = resetMark E c.point u (ans T c u t).1

structure Defense (E : Arena X A R) (N : ℕ) (T : Table X A R I) (V : State X I → Prop) : Prop where
  reply : ∀ c u t, V c → enabled E N c u t → E.ok c.point u (ans T c u t).1 ∧
    ∀ y, E.dest c.point u (ans T c u t).1 = some y → V (nextState E T c u t y)
  infinite : ∀ (x : ℕ → State X I) (p : ℕ → ℕ) (m : ℕ → Option ℕ),
    (∀ i, Edge E N T V (x i) (x (i+1)) (p i) (m i)) → ¬ Wins p

-- Unrestricted memory permits the full preceding history.
def Defender (E : Arena X A R) (N : ℕ) (x : X) (q : Counts) :=
  ∃ (I : Type) (T : Table X A R I) (V : State X I → Prop) (i : I),
    Defense E N T V ∧ V ⟨x,i,q⟩

abbrev Memo (I : Type) := I × Counts × Bool

def old (c : State X (Memo I)) : State X I := ⟨c.point,c.slot.1,c.slot.2.1⟩

def mapped (E : Arena X A R) (c : State X (Memo I)) (u : A) (t : Bool) :=
  if c.slot.2.2 then insertOuter t (E.cmd u) else t

def simulate (E : Arena X A R) (T : Table X A R I) : Table X A R (Memo I) :=
  fun x i u t =>
    let s := if i.2.2 then insertOuter t (E.cmd u) else t
    let r := T x i.1 u s
    (r.1,r.2,go i.2.1 s (E.cmd u),false)

def aligned (N : ℕ) (V : State X I → Prop) (c : State X (Memo I)) :=
  V (old c) ∧ (if c.slot.2.2 then (old c).counts.1 < N ∧
    (old c).counts.1+1 ≤ c.counts.1 else (old c).counts ≤ c.counts)

theorem match_move {c : State X (Memo I)} (h : aligned N V c) (l : enabled E N c u t) :
    enabled E N (old c) u (mapped E c u t) ∧
    go (old c).counts (mapped E c u t) (E.cmd u) ≤ go c.counts t (E.cmd u) := by
  have r := h.2
  unfold mapped
  split <;> rename_i s
  · rw [ite_eq_left s] at r
    have z := first_shift r.1 r.2 l.2
    exact ⟨⟨l.1,z.1⟩,z.2⟩
  · rw [ite_eq_right s] at r
    have z := move_mono r l.2
    exact ⟨⟨l.1,z.1⟩,z.2⟩

theorem map_extension {c z : State X (Memo I)}
    (h : Edge E N (simulate E T) (aligned N V) c z p m) :
    Edge E N T V (old c) (old z) p m := by
  obtain ⟨v,u,t,y,l,d,rfl,rfl,rfl⟩ := h
  exact ⟨v.1,u,mapped E c u t,y,(match_move v l).1,d,rfl,rfl,rfl⟩

theorem aligned_defense (h : Defense E N T V) : Defense E N (simulate E T) (aligned N V) := by
  constructor
  · intro c u t v l
    have g := match_move v l
    have r := h.reply _ _ _ v.1 g.1
    exact ⟨r.1,fun y d => ⟨r.2 y d,g.2⟩⟩
  · intro x p m path
    exact h.infinite (old ∘ x) p m (fun j => map_extension (path j))

theorem one_unit_shift {x : X} {v : Digits} (lt : a < N)
    (win : Defender E N x (a,v)) : Defender E N x (fresh (a+1)) := by
  obtain ⟨I,T,V,i,h,w⟩ := win
  exact ⟨Memo I,simulate E T,aligned N V,(i,(a,v),true),aligned_defense h,w,lt,le_rfl⟩

def Ranked (E : Arena X A R) (N e : ℕ) (T : Table X A R I)
    (V : State X I → Prop) (r : State X I → Rank) :=
  ∀ c z p m, Edge E N T V c z p m → r z ≤ r c ∧ (m = some e → r z < r c)

-- The reset-register property required of the augmented arena.
def TopEven (E : Arena X A R) (e : ℕ) :=
  ∀ (x : ℕ → X) (u : ℕ → A) (v : ℕ → R),
    (∀ i, E.offer (x i) (u i) ∧ E.dest (x i) (u i) (v i) = some (x (i+1))) →
    Often (fun i => resetMark E (x i) (u i) (v i) = some e) →
    Wins (fun i => E.priority (x i) (u i) (v i))

theorem defense_rank (h : Defense E N T V) (top : TopEven E e) :
    ∃ r, Ranked E N e T V r := by
  let B := fun (c z : State X I) (d : Bool) =>
    ∃ p m, Edge E N T V c z p m ∧ (d = true ↔ m = some e)
  have wf : WellFounded (desc B) := by
    apply restart_wf
    intro x d path often
    choose p m edge flag using path
    apply h.infinite x p m edge
    choose u t y g dst eq pr mk using fun i => (edge i).2
    have hit := top (fun i => (x i).point) u (fun i => (ans T (x i) (u i) (t i)).1)
      (fun i => ⟨(g i).1,by rw [dst,eq]; rfl⟩) (by
        intro j
        obtain ⟨i,l,h'⟩ := often j
        exact ⟨i,l,(mk i).symm.trans ((flag i).mp h')⟩)
    exact (funext pr).symm ▸ hit
  obtain ⟨r,hr⟩ := restart_height B wf
  exact ⟨r,fun c z p m h' => by
    have z' := hr c z (decide (m = some e)) ⟨p,m,h',by simp⟩
    exact ⟨z'.1,fun u => z'.2 (by simp [u])⟩⟩

end Parity
