module
public import Parity.Simultaneous

@[expose] public section
namespace Parity

def serialInstruction (i : ℕ) : Option Bool → Inner
  | none => []
  | some b => [(i,b)]

def silentCmd : ℕ → Option Bool → Cmd
  | _, none => .inner []
  | 0, some true => .plus
  | 0, some false => .reset
  | j+1, some b => .inner [(j,b)]

-- At a non-leading level the junior tick bit becomes part of the offer.
inductive Spelling : ℕ → ℕ → Option Bool → Cmd → Prop
  | add (h) : Spelling (h+1) 0 (some true) .plus
  | reset (h) : Spelling (h+1) 0 (some false) .reset
  | idle : Spelling 1 1 none (.inner [])
  | shift {h i b d t} : Spelling (h+1) i b d → admissible d t →
      Spelling (h+2) (i+1) b (.inner (innerCode d t))

variable {k h i N : ℕ} {b : Option Bool} {d : Cmd} {t : Bool}
  {L M : Inner} {o : OrderMap k} {a : Action k} {v : Digits} {q : Counts}

theorem spelling_plain (hk : 0 < k) (range : match b with
    | none => i = k
    | some _ => i < k) : Spelling k i b (silentCmd i b) := by
  induction k using Nat.strong_induction_on generalizing i with
  | h k ih =>
    cases i with
    | zero =>
      cases b with
      | none => change 0 = k at range; omega
      | some u =>
        cases k with
        | zero => omega
        | succ k => cases u <;> first | exact .add k | exact .reset k
    | succ i =>
      cases k with
      | zero => omega
      | succ k =>
        cases k with
        | zero =>
          cases b with
          | none => change i+1 = 1 at range; obtain rfl : i = 0 := (by omega); exact .idle
          | some => change i+1 < 1 at range; omega
        | succ k =>
          have z := ih (k+1) (by omega) (Nat.succ_pos k) (i := i) (by
            cases b <;> simp only at range ⊢ <;> omega)
          have ad : admissible (silentCmd i b) false := by
            cases b with
            | none => trivial
            | some r => cases i <;> cases r <;> first | rfl | trivial
          have eq : silentCmd (i+1) b = .inner (innerCode (silentCmd i b) false) := by
            cases b with
            | none => rfl
            | some r => cases i <;> cases r <;> rfl
          rw [eq]
          exact .shift z ad

theorem spelling_nested {P : Inner → Prop} (hsp : Spelling k i b (.inner L))
    (closed : ∀ M, Spelling k i b (.inner M) → P M) : Nested k P L := by
  induction k using Nat.strong_induction_on generalizing i L P with
  | h k ih =>
    cases hsp with
    | idle => rfl
    | @shift j u _ d t sub ad =>
      have exp : ∀ z, Spelling (j+1) u b z → expandable P z := by
        intro z s
        refine ⟨fun eq => ?_,fun t g => closed _ (.shift s g)⟩
        subst z
        cases s
      refine ⟨d,t,ad,rfl,exp _ sub,?_⟩
      rintro M rfl
      exact ih (j+1) (by omega) sub (fun _ s => exp _ s)

inductive Extra : Inner → Inner → Prop
  | nil (L : Inner) : Extra L L
  | cons (i : ℕ) {L M : Inner} : Extra L M → Extra L ((i,true)::M)

theorem extra_raise (h : Extra L M) : Extra (raiseIndices L) (raiseIndices M) := by
  induction h with
  | nil => exact .nil _
  | cons i _ ih => exact .cons (i+1) ih

theorem extra_code (h : Spelling k i b d) (a : admissible d t) :
    Extra (serialInstruction i b) (innerCode d t) := by
  induction h generalizing t with
  | add | reset => exact .nil _
  | idle => cases t; exact .nil _; exact .cons 0 (.nil _)
  | @shift k j b d r _ g ih =>
    have z := extra_raise (ih g)
    have eq : raiseIndices (serialInstruction j b) = serialInstruction (j+1) b := by cases b <;> rfl
    rw [eq] at z
    cases t
    · exact z
    · exact .cons 0 z

theorem extra_run (h : Extra L M) (g : canInner N v M) :
    ∃ w l, Ticks N v l w ∧ canInner N w L ∧ doInner v M = doInner w L := by
  induction h generalizing v with
  | nil => exact ⟨v,[],.nil,g,rfl⟩
  | cons i _ ih =>
    obtain ⟨w,l,t,c,e⟩ := ih g.2
    exact ⟨w,i::l,.cons (g.1 rfl) t,c,e⟩

def symbolOf : Action k → Option Bool
  | .idle => none
  | .add _ => some true
  | .reset _ => some false

def spelled (o : OrderMap k) (a : Action k) := Spelling k (idx o a) (symbolOf a)
def plain (o : OrderMap k) (a : Action k) := silentCmd (idx o a) (symbolOf a)

theorem plain_spelling (hk : 0 < k) (o : OrderMap k) (a : Action k) :
    spelled o a (plain o a) := by
  apply spelling_plain hk
  cases a with
  | idle => rfl
  | add z | reset z => exact o.bound z

theorem serialInstruction_spec (o : OrderMap k) (a : Action k) (v : Digits) (N : ℕ) :
    (canInner N v (serialInstruction (idx o a) (symbolOf a)) ↔ allowed N o v a) ∧
    doInner v (serialInstruction (idx o a) (symbolOf a)) = change o v a := by
  cases a <;> simp [idx,symbolOf,canInner,doInner,serialInstruction,allowed,change]

theorem spelled_credit {z : Values k} (h : spelled o a d) (g : Can N q t d)
    (u : Credit N z o (consD q)) :
    Credit N (act a z) (perm o a) (consD (go q t d)) := by
  have ad : admissible d t := by
    unfold spelled at h
    generalize idx o a = i at h
    generalize symbolOf a = b at h
    cases h with
    | shift | idle => trivial
    | reset => exact g
    | add => exact g.1
  have s := inner_semantics ad q N
  obtain ⟨w,l,ticks,can,eq⟩ := extra_run (extra_code h ad) (s.1.mpr g)
  have spec := serialInstruction_spec o a w N
  rw [← s.2,eq,spec.2]
  exact action_credit (ticks_credit u ticks) (spec.1.mp can)

theorem plain_go (o : OrderMap k) (a : Action k) (q : Counts) (N : ℕ) :
    (Can N q false (plain o a) ↔ allowed N o (consD q) a) ∧
    consD (go q false (plain o a)) = change o (consD q) a := by
  have aux : ∀ i b, admissible (silentCmd i b) false ∧
      innerCode (silentCmd i b) false = serialInstruction i b := by
    intro i b
    cases b with
    | none => exact ⟨trivial,rfl⟩
    | some u => cases i <;> cases u <;> exact ⟨by first | rfl | trivial,rfl⟩
  have z := aux (idx o a) (symbolOf a)
  have p := inner_semantics z.1 q N
  rw [z.2] at p
  have s := serialInstruction_spec o a (consD q) N
  exact ⟨p.1.symm.trans s.1,p.2.symm.trans s.2⟩

end Parity
