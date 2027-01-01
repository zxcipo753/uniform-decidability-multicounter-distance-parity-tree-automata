module
public import Parity.DomainWidth

@[expose] public section
namespace Parity

-- Peel off one coordinate from the sequence of junior counters.
def unconsD (v : Digits) : Counts := (v 0, fun i => v (i+1))
def consD (q : Counts) : Digits := fun j => Nat.casesOn j q.1 q.2

theorem digits_round (v : Digits) : consD (unconsD v) = v := by
  funext i
  cases i <;> rfl

def raiseIndices (L : Inner) : Inner := L.map fun z => (z.1+1,z.2)

def innerCode (d : Cmd) (t : Bool) : Inner :=
  match d with
  | .inner L => if t then (0,true)::raiseIndices L else raiseIndices L
  | .plus => [(0,true)]
  | .reset => [(0,false)]
  | .bare => []

def admissible (d : Cmd) (t : Bool) :=
  match d with
  | .inner _ => True
  | .plus | .reset => t = false
  | .bare => False

theorem raised_inner (N : ℕ) (q : Counts) (L : Inner) :
    (canInner N (consD q) (raiseIndices L) ↔ canInner N q.2 L) ∧
    doInner (consD q) (raiseIndices L) = consD (q.1,doInner q.2 L) := by
  induction L generalizing q with
  | nil => exact ⟨Iff.rfl,rfl⟩
  | cons a L ih =>
    obtain ⟨j,t⟩ := a
    let v := if t then inc q.2 j else clear q.2 j
    have eq : (if t then inc (consD q) (j+1) else clear (consD q) (j+1)) = consD (q.1,v) := by
      funext i
      cases i <;> cases t <;> simp [v,inc,clear,consD]
    simp only [raiseIndices,List.map_cons,canInner,doInner,eq]
    exact ⟨and_congr Iff.rfl (ih (q.1,v)).1,(ih (q.1,v)).2⟩

theorem inner_semantics {d : Cmd} {t : Bool} (a : admissible d t) (q : Counts) (N : ℕ) :
    (canInner N (consD q) (innerCode d t) ↔ Can N q t d) ∧
    doInner (consD q) (innerCode d t) = consD (go q t d) := by
  have one : inc (consD q) 0 = consD (fresh (q.1+1)) := by
    funext i
    cases i <;> simp [inc,consD,fresh]
  have zero : clear (consD q) 0 = consD (fresh 0) := by
    funext i
    cases i <;> simp [clear,consD,fresh]
  cases d with
  | bare => exact False.elim a
  | plus =>
    change t = false at a
    simp [a,innerCode,canInner,Can,doInner,go,one]
    rfl
  | reset =>
    change t = false at a
    simp [a,innerCode,canInner,Can,doInner,go,zero]
  | inner L =>
    cases t
    · simpa [innerCode,Can,go,spend] using raised_inner N q L
    · simp only [innerCode,↓reduceIte,canInner,doInner,one]
      have s := raised_inner N (fresh (q.1+1)) L
      exact ⟨and_congr (by simp [consD]) s.1,s.2⟩

theorem inner_uncons {d : Cmd} {t : Bool} (a : admissible d t) (v : Digits) (N : ℕ) :
    (canInner N v (innerCode d t) ↔ Can N (unconsD v) t d) ∧
    unconsD (doInner v (innerCode d t)) = go (unconsD v) t d := by
  have z := inner_semantics a (unconsD v) N
  rw [digits_round] at z
  exact ⟨z.1,congrArg unconsD z.2⟩

-- An inner offer can be decoded as a junior operation and a tick choice.
-- Every admissible sibling must also be offered, with identical reply data.
def expandable (P : Inner → Prop) (d : Cmd) :=
  d ≠ .bare ∧ ∀ t, admissible d t → P (innerCode d t)

def Nested : ℕ → (Inner → Prop) → Inner → Prop
  | 0, _, L | 1, _, L => L = []
  | h+2, P, L => ∃ d t, admissible d t ∧ L = innerCode d t ∧ expandable P d ∧
      ∀ M, d = .inner M → Nested (h+1) (fun M => expandable P (.inner M)) M

theorem nested_mono {P Q : Inner → Prop} {L : Inner} {h : ℕ}
    (sub : ∀ M, P M → Nested h P M → Q M) (z : Nested h P L) : Nested h Q L := by
  induction h using Nat.strong_induction_on generalizing P Q L with
  | h h ih =>
    match h with
    | 0 | 1 => exact z
    | k+2 =>
      obtain ⟨d,t,a,eq,exp,g⟩ := z
      exact ⟨d,t,a,eq,⟨exp.1,fun r l => sub _ (exp.2 r l) ⟨d,r,l,rfl,exp,g⟩⟩,fun M e =>
        ih (k+1) (by omega) (fun J r good => ⟨r.1,fun s l => sub _ (r.2 s l)
          ⟨.inner J,s,l,rfl,r,fun _ eq => Cmd.inner.inj eq ▸ good⟩⟩) (g M e)⟩

variable {X A R B : Type} {E : Arena X A R} {h i n N d : ℕ}
  {x y : X} {u : A} {L : Inner}

def SameData (E : Arena X A R) (x : X) (u v : A) :=
  E.ok x u = E.ok x v ∧ E.dest x u = E.dest x v ∧ E.priority x u = E.priority x v

def variants (E : Arena X A R) (x : X) (u : A) (L : Inner) :=
  ∃ v, E.offer x v ∧ E.cmd v = .inner L ∧ SameData E x u v

def Levels (E : Arena X A R) (h : ℕ) :=
  (h = 0 → ∀ x u, E.offer x u → E.cmd u = .inner [] ∨ E.cmd u = .bare) ∧
    ∀ x u L, E.offer x u → E.cmd u = .inner L → Nested h (variants E x u) L

def junior (P : Inner → Prop) (h : ℕ) (d : Cmd) :=
  expandable P d ∧ ∀ M, d = .inner M → Nested h (fun M => expandable P (.inner M)) M

def ordinary : Cmd → Prop
  | .inner _ => True
  | _ => False

open scoped Classical in
noncomputable def reduceArena (E : Arena X A R) (h i n : ℕ) (U : X → Prop) : Arena X (A × Cmd) R where
  offer x z := E.offer x z.1 ∧ if ordinary (E.cmd z.1) then junior (variants E x z.1) h z.2
    else z.2 = .bare ∧ (E.cmd z.1 = .plus → i < n)
  cmd := Prod.snd
  ok x z r := E.ok x z.1 r ∧ ∀ y, E.dest x z.1 r = some y → U y
  dest x z r := if ordinary (E.cmd z.1) then E.dest x z.1 r else none
  priority x z := E.priority x z.1
  mark _ _ _ := 0

theorem reduced_dest {U : X → Prop} {z : A × Cmd} {r : R}
    (a : (reduceArena E h i n U).dest x z r = some y) :
    ordinary (E.cmd z.1) ∧ E.dest x z.1 r = some y := by
  simp only [reduceArena] at a
  split at a
  · exact ⟨by assumption,a⟩
  · contradiction

theorem reduced_levels (U : X → Prop) (E : Arena X A R) (h i n : ℕ) :
    Levels (reduceArena E (h+1) i n U) (h+1) ∧ BareEnds (reduceArena E (h+1) i n U) := by
  refine ⟨⟨by simp,?_⟩,?_⟩
  · rintro x ⟨u,d⟩ M ⟨o,g⟩ eq
    change d = .inner M at eq
    subst d
    by_cases a : ordinary (E.cmd u)
    · rw [ite_eq_left a] at g
      apply nested_mono _ (g.2 M rfl)
      intro L low good
      -- Retain exactly the variants that themselves decode recursively.
      exact ⟨(u,.inner L),⟨o,by rw [ite_eq_left a]; exact ⟨low,fun _ eq => Cmd.inner.inj eq ▸ good⟩⟩,rfl,rfl,rfl,rfl⟩
    · rw [ite_eq_right a] at g
      cases g.1
  · intro x z r y o d
    have a := (reduced_dest d).1
    have v := o.2
    rw [ite_eq_left a] at v
    exact v.1.1

end Parity
