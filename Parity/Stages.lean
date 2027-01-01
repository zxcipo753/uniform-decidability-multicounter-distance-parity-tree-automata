module
public import Parity.Emission
public import Parity.Splice

@[expose] public section
namespace Parity

-- Stage indices start at zero. Depth is the greatest index reached in
-- the round. The current arrival is appended before any decision.
abbrev Buffers (M : Type) := ℕ → List (Block M)
variable {M : Type}

def pending (B : Buffers M) : ℕ → List M
  | 0 => []
  | j+1 => dataOf (B j) ++ pending B j

structure Cascade (old new : Buffers M) (input : ℕ → Block M) (depth : ℕ) : Prop where
  flush : ∀ i < depth, new i = [] ∧ (input (i+1)).2 = dataOf (old i ++ [input i])
  keep : new depth = old depth ++ [input depth]
  higher : ∀ i, depth < i → new i = old i

variable {B B' : Buffers M} {u : ℕ → Block M} {i j d m : ℕ}

theorem arrival_word (h : Cascade B B' u d) (hit : j ≤ d) :
    (u j).2 = pending B j ++ (u 0).2 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have cell : dataOf [u j] = (u j).2 := by simp [dataOf]
    rw [(h.flush j hit).2,data_append,cell,ih (by omega),pending,List.append_assoc]

theorem cascade_prefix (h : Cascade B B' u d) (hit : j ≤ d) : pending B' j = [] := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pending,(h.flush j hit).1,ih (by omega)]; rfl

theorem pending_step (h : Cascade B B' u d) (above : d < m) :
    pending B' m = pending B m ++ (u 0).2 := by
  induction m,above using Nat.le_induction with
  | base =>
    rw [pending,h.keep,data_append,cascade_prefix h le_rfl,pending,List.append_nil,
      List.append_assoc]
    have eq : dataOf [u d] = (u d).2 := by simp [dataOf]
    rw [eq,arrival_word h le_rfl]
  | succ i lt ih => rw [pending,h.higher i lt,ih,pending,List.append_assoc]

variable {D : ℕ → ℕ} {P : ℕ → Buffers M} {U : ℕ → ℕ → Block M}

def Timeline (P : ℕ → Buffers M) (U : ℕ → ℕ → Block M) (D : ℕ → ℕ) (m : ℕ) :=
  (∀ i, P 0 i = []) ∧ ∀ t, D t < m ∧ Cascade (P t) (P (t+1)) (U t) (D t)

theorem pending_empty {B : Buffers M} (h : ∀ i, B i = []) (j : ℕ) : pending B j = [] := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pending,h,ih]; rfl

theorem piece_join (w : ℕ → M) (i l t : ℕ) :
    piece w i (l+t) = piece w i l ++ piece w (i+l) t := by
  induction l generalizing i with
  | zero => simp [piece]
  | succ l ih =>
    rw [Nat.succ_add,piece,ih,piece,show i+1+l = i+(l+1) by omega]
    rfl

theorem partition_word (h : Timeline P U D m) (w : ℕ → M)
    (start : ∀ t, (U t 0).2 = [w t]) (t : ℕ) : pending (P t) m = piece w 0 t := by
  induction t with
  | zero => exact pending_empty h.1 _
  | succ t ih =>
    rw [pending_step (h.2 t).2 (h.2 t).1,ih,start]
    rw [piece_join w 0 t 1,Nat.zero_add]
    rfl

-- On every interval with no clearing of stage j, its queue at the
-- interval end is precisely the old queue followed by all arrivals.
def stream (U : ℕ → ℕ → Block M) (D : ℕ → ℕ) (j t : ℕ) :=
  if j ≤ D t then [U t j] else []

theorem retained (h : Timeline P U D m) {a b : ℕ} (ab : a ≤ b)
    (no : ∀ i, a ≤ i → i < b → D i ≤ j) :
    P b j = P a j ++ spanWord (stream U D j) a b := by
  induction b,ab using Nat.le_induction with
  | base => simp [span_empty]
  | succ b le ih =>
    have step := (h.2 b).2
    rw [spanWord,ite_eq_left le,← List.append_assoc,← ih (fun i l r => no i l (by omega))]
    rcases (no b le (Nat.lt_succ_self b)).eq_or_lt with eq|lt
    · subst j
      simpa only [stream,le_refl,↓reduceIte] using step.keep
    · simpa [stream,Nat.not_le.mpr lt] using step.higher j lt

def StageFair (D : ℕ → ℕ) (stable : ℕ → Prop) (m : ℕ) :=
  ∀ j < m, ¬ stable j → Often (fun i => j ≤ D i) → Often (fun i => j < D i)

theorem last_stage {stable : ℕ → Prop} (h : Timeline P U D m) (fair : StageFair D stable m) :
    ∃ j < m, stable j ∧ ∃ a,
      (∀ i ≤ j, P a i = []) ∧ (∀ t ≥ a, D t ≤ j) ∧ Often (fun t => D t = j) ∧
      ∀ b ≥ a, P b j = spanWord (stream U D j) a b := by
  classical
  obtain ⟨j,⟨l,last⟩,hit⟩ := finite_peak (p := D) m ⟨0,fun t _ => (h.2 t).1.le⟩
  obtain ⟨t,_,eq⟩ := hit 0
  have jm : j < m := eq ▸ (h.2 t).1
  have st : stable j := by
    by_contra unstable
    have freq : Often (fun i => j ≤ D i) := by
      intro b
      obtain ⟨i,lo,e⟩ := hit b
      exact ⟨i,lo,e.ge⟩
    obtain ⟨i,lo,e⟩ := fair j jm unstable freq l
    exact Nat.not_lt_of_ge (last i lo) e
  let a := Nat.find (show ∃ a, ∀ t ≥ a, D t ≤ j from ⟨l,last⟩)
  have tail : ∀ t ≥ a, D t ≤ j := Nat.find_spec (show ∃ a, ∀ t ≥ a, D t ≤ j from ⟨l,last⟩)
  have empty : ∀ i ≤ j, P a i = [] := by
    intro i le
    by_cases zero : a = 0
    · rw [zero,h.1]
    have high : j < D (a-1) := by
      by_contra! lo
      have earlier : ∀ t ≥ a-1, D t ≤ j := by
        intro t ht
        rcases ht.eq_or_lt with e|lt
        · exact e ▸ lo
        · exact tail t (by omega)
      have small : a ≤ a-1 := Nat.find_min' (show ∃ a, ∀ t ≥ a, D t ≤ j from ⟨l,last⟩) earlier
      omega
    have z := ((h.2 (a-1)).2.flush i (le.trans_lt high)).1
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ a)] at z
  exact ⟨j,jm,st,a,empty,tail,hit,fun b l' => by
    rw [retained h l' (fun i g _ => tail i g),empty j le_rfl,List.nil_append]⟩

theorem interval_pending (h : Timeline P U D m) {w : ℕ → M}
    (start : ∀ t, (U t 0).2 = [w t]) {a b : ℕ} (ab : a ≤ b)
    (no : ∀ i, a ≤ i → i < b → D i ≤ j) :
    pending (P b) (j+1) = pending (P a) (j+1) ++ piece w a (b-a) := by
  induction b,ab using Nat.le_induction with
  | base => simp [piece]
  | succ b le ih =>
    rw [pending_step (h.2 b).2 (Nat.lt_succ_of_le (no b le (by omega))),start,
      ih (fun i l r => no i l (by omega)),List.append_assoc,
      show b+1-a = b-a+1 by omega,piece_join w a (b-a) 1,Nat.add_sub_of_le le]
    rfl

theorem actual_group (h : Timeline P U D m) {w : ℕ → M}
    (start : ∀ t, (U t 0).2 = [w t]) {a b : ℕ} (ab : a ≤ b)
    (no : ∀ i, a ≤ i → i < b → D i ≤ j)
    (left : pending (P a) j = []) (right : pending (P b) j = []) :
    dataOf (spanWord (stream U D j) a b) = piece w a (b-a) := by
  have eq := interval_pending h start ab no
  rw [pending,pending,left,right,List.append_nil,List.append_nil,
    retained h ab no,data_append] at eq
  exact List.append_cancel_left eq

theorem stable_boundaries {stable : ℕ → Prop} (h : Timeline P U D m) (fair : StageFair D stable m)
    {w : ℕ → M} (start : ∀ t, (U t 0).2 = [w t]) :
    ∃ j < m, stable j ∧ ∃ cut : ℕ → ℕ, StrictMono cut ∧
      (∀ i ≤ j, P (cut 0) i = []) ∧ (∀ t ≥ cut 0, D t ≤ j) ∧
      (∀ t, D (cut (t+1)-1) = j) ∧
      ∀ a b, a ≤ b → dataOf (spanWord (stream U D j) (cut a) (cut b)) =
        piece w (cut a) (cut b - cut a) := by
  obtain ⟨i,im,st,l,empty,no,hit,_⟩ := last_stage h fair
  choose next ge event using hit
  let cut := fun t => Nat.rec (motive := fun _ => ℕ) l (fun _ k => next k + 1) t
  have inc : StrictMono cut := strictMono_nat_of_lt_succ
    (fun t => Nat.lt_succ_of_le (ge (cut t)))
  have clear : ∀ a, pending (P (cut a)) i = [] := by
    rintro (_|a)
    · change pending (P l) i = []
      suffices ∀ k ≤ i, pending (P l) k = [] from this i le_rfl
      intro k
      induction k with
      | zero => exact fun _ => rfl
      | succ k ih =>
        intro le
        rw [pending,empty k (by omega),ih (by omega)]
        rfl
    · exact cascade_prefix (h.2 (next (cut a))).2 (event _).ge
  refine ⟨i,im,st,cut,inc,empty,no,fun t => event (cut t),?_⟩
  intro a b le
  exact actual_group h start (inc.monotone le)
    (fun t lo _ => no t ((inc.monotone (Nat.zero_le a)).trans lo)) (clear a) (clear b)

end Parity
