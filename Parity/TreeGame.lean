module
public import Parity.Serial
public import Parity.Infinite

@[expose] public section
namespace Parity

variable {k b d : ℕ} {Q S O R : Type}

def code (a : Fin k) (u : Fin 3) : Action k :=
  if u = 2 then .reset a else if u = 1 then .add a else .idle

def vector (u : Fin k → Fin 3) (z : Values k) : Values k :=
  fun a => updateCounter (u a) (z a)

def chain (u : Fin k → Fin 3) (ts : Fin k → List ℕ) (xs : List (Fin k)) : List (Step k) :=
  xs.map fun a => (ts a,code a (u a))

theorem act_code (a y : Fin k) (u : Fin k → Fin 3) (z : Values k) :
    act (code a (u a)) z y = if y = a then vector u z a else z y := by
  unfold code vector updateCounter
  split_ifs <;> simp_all [act]

theorem chain_vector (u : Fin k → Fin 3) (ts : Fin k → List ℕ)
    (z : Values k) (xs : List (Fin k)) (nd : xs.Nodup) (y : Fin k) :
    runList z (chain u ts xs) y = if y ∈ xs then vector u z y else z y := by
  induction xs generalizing z with
  | nil => simp [chain,runList]
  | cons a as ih =>
    obtain ⟨ne,hd⟩ := List.nodup_cons.mp nd
    change runList (act (code a (u a)) z) (chain u ts as) y = _
    rw [ih _ hd]
    by_cases e : y = a
    · subst y
      simp [ne,act_code]
    · simp [vector,act_code,e]

theorem chain_safe (u : Fin k → Fin 3) (ts : Fin k → List ℕ)
    (z : Values k) (xs : List (Fin k)) (nd : xs.Nodup)
    (start : ∀ a, z a ≤ b) (finish : ∀ a ∈ xs, vector u z a ≤ b) :
    safe b z (chain u ts xs) := by
  induction xs generalizing z with
  | nil => exact start
  | cons a as ih =>
    obtain ⟨ne,hd⟩ := List.nodup_cons.mp nd
    refine ⟨start,ih _ hd ?_ ?_⟩
    · intro y
      rw [act_code]
      split
      · exact finish a (by simp)
      · exact start y
    · intro y hy
      have e : y ≠ a := by rintro rfl; contradiction
      simpa [vector,act_code,e] using finish y (by simp [hy])

-- The finite offer and response alphabets index totalized DNF moves.
-- Positions retain child histories in reverse chronological order.
structure TreeAut (S Q O R : Type) (k d : ℕ) where
  start : Q
  next : S → Q → O → R → Bool × Q × Fin (d+1) × (Fin k → Fin 3)

abbrev Tree (S : Type) := List Bool → S
abbrev Runner (O R : Type) := List R → O

def location (A : TreeAut S Q O R k d) (t : Tree S) (s : Runner O R) :
    List R → List Bool × Q
  | [] => ([],A.start)
  | r :: h =>
    let x := location A t s h
    let e := A.next (t x.1) x.2 (s h) r
    (e.1 :: x.1,e.2.1)

def edge (A : TreeAut S Q O R k d) (t : Tree S) (s : Runner O R) (h : List R) (r : R) :=
  let x := location A t s h
  A.next (t x.1) x.2 (s h) r

def total (A : TreeAut S Q O R k d) (t : Tree S) (s : Runner O R) : List R → Values k
  | [] => 0
  | r :: h => vector (edge A t s h r).2.2.2 (total A t s h)

def past {X : Type} (r : ℕ → X) : ℕ → List X
  | 0 => []
  | i+1 => r i :: past r i

def Accept (A : TreeAut S Q O R k d) (t : Tree S) (s : Runner O R) :=
  ∀ r : ℕ → R, Wins (fun i => (edge A t s (past r i) (r i)).2.2.1.val)

def D (A : TreeAut S Q O R k d) (t : Tree S) (b : ℕ) :=
  ∃ s : Runner O R, Accept A t s ∧ ∀ h a, total A t s h a ≤ b

structure Schedule (R : Type) (k : ℕ) where
  before : List R → List ℕ
  after : List R → R → Fin k → List ℕ

def script (A : TreeAut S Q O R k d) (t : Tree S) (s : Runner O R) (T : Schedule R k) :
    List R → List (Step k)
  | [] => []
  | r :: h => script A t s T h ++ (T.before h,Action.idle) ::
    chain (edge A t s h r).2.2.2 (T.after h r) (List.finRange k)

def padded (k : ℕ) (p : ℕ → ℕ) (i : ℕ) :=
  if i % (k+1) = 0 then p (i/(k+1)) else 0

theorem padded_peak {p : ℕ → ℕ} {h : ℕ} (k : ℕ) :
    Peak (padded k p) h ↔ Peak p h := by
  have pos := Nat.succ_pos k
  have eq : ∀ i, padded k p (i*(k+1)) = p i := fun i => by
    simp [padded,Nat.mul_div_cancel i pos]
  constructor
  · rintro ⟨⟨a,bd⟩,hit⟩
    have le : ∀ i ≥ a, p i ≤ h := fun i l => by
      rw [← eq i]
      exact bd _ (l.trans (Nat.le_mul_of_pos_right i pos))
    refine ⟨⟨a,le⟩,fun j => ?_⟩
    by_cases z : h = 0
    · exact ⟨a+j,by omega,by have := le (a+j) (by omega); omega⟩
    obtain ⟨i,lo,e⟩ := hit (j*(k+1))
    refine ⟨i/(k+1),(Nat.le_div_iff_mul_le pos).mpr lo,?_⟩
    unfold padded at e
    split at e
    · exact e
    · omega
  · rintro ⟨⟨a,bd⟩,hit⟩
    refine ⟨⟨a*(k+1),fun i l => ?_⟩,fun j => ?_⟩
    · unfold padded
      split
      · exact bd _ ((Nat.le_div_iff_mul_le pos).mpr l)
      · exact Nat.zero_le _
    · obtain ⟨i,lo,e⟩ := hit j
      exact ⟨i*(k+1),lo.trans (Nat.le_mul_of_pos_right i pos),(eq i).trans e⟩

theorem padded_wins {p : ℕ → ℕ} (k : ℕ) : Wins (padded k p) ↔ Wins p :=
  ⟨fun ⟨h,e,w⟩ => ⟨h,e,(padded_peak k).mp w⟩,fun ⟨h,e,w⟩ => ⟨h,e,(padded_peak k).mpr w⟩⟩

def P (A : TreeAut S Q O R k d) (t : Tree S) (b : ℕ) :=
  ∃ s : Runner O R, ∃ T : Schedule R k,
    (∀ r : ℕ → R, Wins (padded k (fun i => (edge A t s (past r i) (r i)).2.2.1.val))) ∧
    ∀ h, Legal b (initialOrder k) 0 (script A t s T h)

variable {A : TreeAut S Q O R k d} {t : Tree S} {s : Runner O R} {T : Schedule R k}

theorem script_total (h : List R) : runList 0 (script A t s T h) = total A t s h := by
  induction h with
  | nil => rfl
  | cons r h ih =>
    rw [script,run_join,ih,runList,act,total]
    funext y
    rw [chain_vector _ _ _ _ (List.nodup_finRange _)]
    simp

theorem script_safe (bound : ∀ h a, total A t s h a ≤ b) (h : List R) :
    safe b 0 (script A t s T h) := by
  induction h with
  | nil => exact fun _ => Nat.zero_le _
  | cons r h ih =>
    rw [script]
    apply safe_join ih
    rw [script_total]
    exact ⟨bound h,chain_safe _ _ _ _ (List.nodup_finRange _) (bound h)
      (fun a _ => bound (r::h) a)⟩

def silent (R : Type) (k : ℕ) : Schedule R k := ⟨fun _ => [],fun _ _ _ => []⟩

theorem script_quiet (A : TreeAut S Q O R k d) (t : Tree S) (s : Runner O R) (h : List R) :
    Quiet (script A t s (silent R k) h) := by
  induction h with
  | nil => simp [Quiet,script]
  | cons r h ih =>
    intro m hm
    rw [script] at hm
    rcases List.mem_append.mp hm with old|new
    · exact ih m old
    rcases List.mem_cons.mp new with e|e
    · subst m; rfl
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp e
    rfl

theorem projection (A : TreeAut S Q O R k d) (t : Tree S) (b : ℕ) :
    (D A t b → P A t b) ∧ (P A t b → D A t ((b+1)^k-1)) := by
  constructor
  · rintro ⟨s,even,bound⟩
    exact ⟨s,silent R k,fun r => (padded_wins k).mpr (even r),fun h => quiet_legal (script_safe bound h)
      (script_quiet A t s h) (fun _ => le_rfl)⟩
  · rintro ⟨s,T,even,ok⟩
    refine ⟨s,fun r => (padded_wins k).mp (even r),fun h => ?_⟩
    have m := safe_end (legal_projects (ok h) (initial_credit b k))
    rw [script_total] at m
    exact m

end Parity
