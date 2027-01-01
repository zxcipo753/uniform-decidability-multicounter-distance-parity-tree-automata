module
public import Parity.Levels
public import Parity.Height

@[expose] public section
namespace Parity

-- Inner operations use indices relative to level two. An inner command
-- contains its ordered inner ticks followed by its prescribed action.
abbrev Inner := List (ℕ × Bool)

def doInner (v : Digits) : Inner → Digits
  | [] => v
  | (i,c)::us => doInner (if c then inc v i else clear v i) us

def canInner (N : ℕ) (v : Digits) : Inner → Prop
  | [] => True
  | (i,c)::us => (c = true → v i < N) ∧ canInner N (if c then inc v i else clear v i) us

inductive Cmd
  | inner (us : Inner)
  | plus
  | reset
  | bare

abbrev Counts := ℕ × Digits
def fresh (a : ℕ) : Counts := (a,0)

def spend (x : Counts) (t : Bool) := if t then fresh (x.1+1) else x

def Can (N : ℕ) (x : Counts) (t : Bool) : Cmd → Prop
  | .inner us => (t = true → x.1 < N) ∧ canInner N (spend x t).2 us
  | .plus => t = false ∧ x.1 < N
  | .reset | .bare => t = false

-- A bare offer only has terminal replies, so its output vector is unused.
def go (x : Counts) (t : Bool) : Cmd → Counts
  | .inner us => ((spend x t).1,doInner (spend x t).2 us)
  | .plus => fresh (x.1+1)
  | .reset | .bare => fresh 0

def insertOuter (t : Bool) : Cmd → Bool
  | .inner _ => true
  | _ => t

variable {N b a : ℕ} {u : Cmd} {x y : Counts} {t : Bool}

theorem inner_mono {v w : Digits} (us : Inner) (le : v ≤ w) (ok : canInner N w us) :
    canInner N v us ∧ doInner v us ≤ doInner w us := by
  induction us generalizing v w with
  | nil => exact ⟨trivial,le⟩
  | cons m us ih =>
    obtain ⟨i,c⟩ := m
    have aux : (if c then inc v i else clear v i) ≤ (if c then inc w i else clear w i) := by
      intro j
      cases c <;> simp only [Bool.false_eq_true,↓reduceIte,inc,clear] <;> split_ifs <;>
        first | exact le _ | exact Nat.succ_le_succ (le _) | exact le_rfl
    obtain ⟨l,r⟩ := ih aux ok.2
    exact ⟨⟨fun e => (le i).trans_lt (ok.1 e),l⟩,r⟩

theorem move_mono (le : x ≤ y) (ok : Can N y t u) :
    Can N x t u ∧ go x t u ≤ go y t u := by
  cases u with
  | inner us =>
    have s : spend x t ≤ spend y t := by
      cases t
      · exact le
      · exact ⟨Nat.succ_le_succ le.1,le_rfl⟩
    have h := inner_mono us s.2 ok.2
    exact ⟨⟨fun e => le.1.trans_lt (ok.1 e),h.1⟩,s.1,h.2⟩
  | plus => exact ⟨⟨ok.1,le.1.trans_lt ok.2⟩,Nat.succ_le_succ le.1,le_rfl⟩
  | reset | bare => exact ⟨ok,le_rfl⟩

theorem first_shift (lt : x.1 < N) (xy : x.1+1 ≤ y.1) (ok : Can N y t u) :
    Can N x (insertOuter t u) u ∧ go x (insertOuter t u) u ≤ go y t u := by
  cases u with
  | inner us =>
    have s : spend x true ≤ spend y t := by
      refine ⟨?_,fun _ => Nat.zero_le _⟩
      cases t
      · exact xy
      · exact xy.trans (Nat.le_succ _)
    have h := inner_mono us s.2 ok.2
    exact ⟨⟨fun _ => lt,h.1⟩,s.1,h.2⟩
  | plus => exact ⟨⟨ok.1,lt⟩,Nat.succ_le_succ (Nat.le_of_succ_le xy),le_rfl⟩
  | reset | bare => exact ⟨ok,le_rfl⟩

-- A cap change leaves inner operations unchanged. At the larger cap
-- the simulated outer excess can fall to zero at a reset.
def Offset (a b : ℕ) (x y : Counts) :=
  y.1 ≤ b ∧ x.1 ≤ a + y.1 ∧ x.2 = y.2

theorem inner_raise {v : Digits} (us : Inner) (le : b ≤ N) (ok : canInner b v us) :
    canInner N v us := by
  induction us generalizing v with
  | nil => trivial
  | cons m us ih =>
    obtain ⟨i,c⟩ := m
    exact ⟨fun e => (ok.1 e).trans_le le,ih ok.2⟩

theorem offset_move (room : a+b+1 ≤ N) (h : Offset a b x y) (ok : Can b y t u) :
    Can N x t u ∧ Offset a b (go x t u) (go y t u) := by
  obtain ⟨p,q,r⟩ := h
  cases u with
  | inner us =>
    have s : Offset a b (spend x t) (spend y t) := by
      cases t
      · exact ⟨p,q,r⟩
      · exact ⟨ok.1 rfl,by change x.1+1 ≤ a+(y.1+1); omega,rfl⟩
    have g := inner_raise us (show b ≤ N by omega) ok.2
    rw [← s.2.2] at g
    exact ⟨⟨fun _ => by omega,g⟩,s.1,s.2.1,congrArg (fun v => doInner v us) s.2.2⟩
  | plus =>
    exact ⟨⟨ok.1,by omega⟩,ok.2,by change x.1+1 ≤ a+(y.1+1); omega,rfl⟩
  | reset | bare => exact ⟨ok,Nat.zero_le _,Nat.zero_le _,rfl⟩

end Parity
