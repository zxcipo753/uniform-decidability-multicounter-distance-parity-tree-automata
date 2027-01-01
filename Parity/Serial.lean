module
public import Parity.Levels

@[expose] public section
namespace Parity

inductive Action (k : ℕ)
  | idle
  | add (a : Fin k)
  | reset (a : Fin k)

abbrev Step (k : ℕ) := List ℕ × Action k
abbrev Values (k : ℕ) := Fin k → ℕ

variable {b k : ℕ} {o : OrderMap k} {v w : Digits} {z : Values k}
  {A : Action k} {l : List ℕ} {L : List (Step k)}

def act : Action k → Values k → Values k
  | .idle, x => x
  | .add a, x => fun y => if y = a then x a+1 else x y
  | .reset a, x => fun y => if y = a then 0 else x y

def idx (o : OrderMap k) : Action k → ℕ
  | .idle => k
  | .add a | .reset a => o.pos a

def perm (o : OrderMap k) : Action k → OrderMap k
  | .reset a => reorder o a
  | _ => o

def change (o : OrderMap k) (v : Digits) : Action k → Digits
  | .idle => v
  | .add a => inc v (o.pos a)
  | .reset a => clear v (o.pos a)

def allowed (b : ℕ) (o : OrderMap k) (v : Digits) : Action k → Prop
  | .add a => v (o.pos a) < b
  | _ => True

-- Every increase, including one in the middle of a tick sequence, is tested.
inductive Ticks (b : ℕ) : Digits → List ℕ → Digits → Prop
  | nil {v : Digits} : Ticks b v [] v
  | cons {v w : Digits} {i : ℕ} {l : List ℕ} : v i < b → Ticks b (inc v i) l w → Ticks b v (i :: l) w

inductive Legal (b : ℕ) : OrderMap k → Digits → List (Step k) → Prop
  | nil {o : OrderMap k} {v : Digits} : Legal b o v []
  | cons {o : OrderMap k} {v w : Digits} {l : List ℕ} {A : Action k} {L : List (Step k)} : List.Pairwise (· < ·) l → (∀ i ∈ l, i < idx o A) →
      Ticks b v l w → allowed b o w A → Legal b (perm o A) (change o w A) L →
      Legal b o v ((l,A) :: L)

def safe (b : ℕ) (z : Values k) : List (Step k) → Prop
  | [] => ∀ a, z a ≤ b
  | (_,A)::L => (∀ a, z a ≤ b) ∧ safe b (act A z) L

def runList (z : Values k) : List (Step k) → Values k
  | [] => z
  | (_,A)::L => runList (act A z) L

def Lower (z : Values k) (o : OrderMap k) (v : Digits) := ∀ a, v (o.pos a) ≤ z a

def Credit (b : ℕ) (z : Values k) (o : OrderMap k) (v : Digits) :=
  ∀ a, z a + remaining b v (o.pos a) ≤ cap k b

theorem initial_credit (b k : ℕ) : Credit b 0 (initialOrder k) 0 :=
  fun a => by
    simp only [Pi.zero_apply,Nat.zero_add]
    exact (remaining_bound ..).trans (cap_mono b a.isLt)

theorem ticks_credit (h : Credit b z o v) (t : Ticks b v l w) : Credit b z o w := by
  induction t with
  | nil => exact h
  | cons lt _ ih => exact ih (fun a => (Nat.add_le_add_left (remaining_inc lt _).1 _).trans (h a))

theorem action_credit (h : Credit b z o v) (g : allowed b o v A) :
    Credit b (act A z) (perm o A) (change o v A) := by
  intro a
  have hz := h a
  cases A with
  | idle => exact hz
  | add x =>
    have e := remaining_inc (show v (o.pos x) < b from g) (o.pos a)
    simp only [act,perm,change]
    split
    · subst x
      omega
    · omega
  | reset x =>
    simp only [act,perm,change]
    split
    · rw [Nat.zero_add]
      exact (remaining_bound ..).trans (cap_mono b ((reorder o x).bound a))
    · rename_i ne
      exact (Nat.add_le_add_left (remaining_clear (k := k) v b (mt (@o.inj a x) ne)) _).trans hz

theorem legal_projects (h : Legal b o v L) (u : Credit b z o v) :
    safe (cap k b) z L := by
  induction h generalizing z with
  | nil => exact fun a => (Nat.le_add_right _ _).trans (u a)
  | cons _ _ t g _ ih =>
    exact ⟨fun a => (Nat.le_add_right _ _).trans (u a),ih (action_credit (ticks_credit u t) g)⟩

theorem lower_action (h : Lower z o v) (A : Action k) :
    Lower (act A z) (perm o A) (change o v A) := by
  intro a
  have hz := h a
  cases A with
  | idle => exact hz
  | add x =>
    by_cases e : a = x
    · subst a; simpa [act,perm,change,inc] using hz
    · simp [act,perm,change,inc,e,mt (@o.inj a x) e]
      split <;> omega
  | reset x =>
    simp only [act,perm,change,clear,reorder,moveLast]
    have := @o.inj a x
    have := o.bound x
    split_ifs <;> subst_vars <;> omega

theorem safe_head (h : safe b z L) : ∀ a, z a ≤ b := by
  cases L with
  | nil => exact h
  | cons => exact h.1

def Quiet (L : List (Step k)) := ∀ m ∈ L, m.1 = []

theorem quiet_legal (s : safe b z L) (q : Quiet L) (h : Lower z o v) : Legal b o v L := by
  induction L generalizing z o v with
  | nil => exact .nil
  | cons m L ih =>
    obtain ⟨l,A⟩ := m
    have e : l = [] := q (l,A) (by simp)
    subst l
    refine .cons .nil (by simp) .nil ?_ (ih s.2 (fun m hm => q m (by simp [hm])) (lower_action h A))
    cases A with
    | add x =>
      have bound := safe_head s.2 x
      simp only [act,↓reduceIte] at bound
      exact (h x).trans_lt bound
    | _ => trivial

theorem safe_join {L R : List (Step k)} (h : safe b z L) (g : safe b (runList z L) R) :
    safe b z (L++R) := by
  induction L generalizing z with
  | nil => exact g
  | cons m L ih => exact ⟨h.1,ih h.2 g⟩

theorem safe_end (h : safe b z L) : ∀ a, runList z L a ≤ b := by
  induction L generalizing z with
  | nil => exact h
  | cons m L ih => exact ih h.2

theorem run_join (z : Values k) (L R : List (Step k)) :
    runList z (L++R) = runList (runList z L) R := by
  induction L generalizing z with
  | nil => rfl
  | cons m L ih => exact ih _

end Parity
