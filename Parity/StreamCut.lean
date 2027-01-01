module
public import Parity.Stages
public import Parity.Extraction

@[expose] public section
namespace Parity

variable {M : Type} {Q C : Type} {r m n j c : ℕ} {D : ℕ → ℕ} {stable : ℕ → Prop}

def aggregate [Monoid M] (B : Buffers M) : ℕ → M
  | 0 => 1
  | i+1 => (summaries (B i)).prod * aggregate B i

variable {P : ℕ → Buffers (Letter Q C r)} {U : ℕ → ℕ → Block (Letter Q C r)}
  {w : ℕ → Letter Q C r} {p : Q}

theorem single_cover (f : Letter Q C r) : Covers n [f] f := by
  intro x u y v l t
  cases t with
  | cons _ e z => cases z; simpa

theorem single_real (f : Letter Q C r) : Realizes 1 [f] f := by
  intro x y l e
  refine ⟨updateAll l 0,?_⟩
  have bound : ∀ a, updateAll l 0 a ≤ 1 := by
    intro a
    simp only [updateAll,updateCounter,Pi.zero_apply]
    split_ifs <;> omega
  simpa using! Travel.cons (fun _ => Nat.zero_le 1) e (Travel.nil bound)

theorem prefix_covers {B : Buffers (Letter Q C r)} (h : ∀ i, CoveredList n (B i)) :
    Covers n (pending B m) (aggregate B m) := by
  induction m with
  | zero => exact total_cover (u := []) (by simp [CoveredList])
  | succ m ih => exact product_covers (total_cover (h m)) ih

theorem prefix_realizes {B : Buffers (Letter Q C r)}
    (h : ∀ i < m, Realizes c (dataOf (B i)) (summaries (B i)).prod) :
    Realizes (m*c) (pending B m) (aggregate B m) := by
  induction m with
  | zero => exact total_real (u := []) (by simp [RealList])
  | succ m ih =>
    rw [Nat.succ_mul,Nat.add_comm]
    exact product_realizes (h m (by omega)) (ih (fun i g => h i (by omega)))

theorem stream_covers {a b : ℕ} (ab : a ≤ b)
    (h : ∀ t, j ≤ D t → Covers n (U t j).2 (U t j).1) :
    CoveredList n (spanWord (stream U D j) a b) := by
  induction b,ab using Nat.le_induction with
  | base => simp [span_empty,CoveredList]
  | succ b le ih =>
    intro z m'
    rw [spanWord,ite_eq_left le] at m'
    rcases List.mem_append.mp m' with old|new
    · exact ih z old
    unfold stream at new
    split at new
    · obtain rfl := List.mem_singleton.mp new
      exact h _ ‹j ≤ D b›
    · contradiction

def groupSummary (U : ℕ → ℕ → Block (Letter Q C r)) (D : ℕ → ℕ) (j : ℕ)
    (cut : ℕ → ℕ) (a b : ℕ) :=
  (summaries (spanWord (stream U D j) (cut a) (cut b))).prod

def streamTest (p : Q) (P : ℕ → Buffers (Letter Q C r))
    (U : ℕ → ℕ → Block (Letter Q C r)) (D : ℕ → ℕ) (m j : ℕ) (cut : ℕ → ℕ) :=
  let g := groupSummary U D j cut
  LoopCut p (fun a => aggregate (P (cut 0)) m * g 0 a) g

-- The reverse transfer refers to actual queues and cuts, with one
-- uniform estimate for each stage and each subsequent group.
theorem stream_sound {cut : ℕ → ℕ} (h : Timeline P U D m)
    (start : ∀ t, (U t 0).2 = [w t]) (inc : StrictMono cut)
    (clear : ∀ a, pending (P (cut a)) j = [])
    (no : ∀ t ≥ cut 0, D t ≤ j)
    (prefixes : ∀ i < m, Realizes c (dataOf (P (cut 0) i)) (summaries (P (cut 0) i)).prod)
    (factors : ∀ a b, a ≤ b → Realizes c (dataOf (spanWord (stream U D j) (cut a) (cut b)))
      (groupSummary U D j cut a b)) (win : streamTest p P U D m j cut) :
    AcceptFrom w (2*(m+1)*c) 0 p 0 := by
  obtain ⟨q,l,a,mono,entry,groups⟩ := win
  have real : ∀ i k, i ≤ k → Realizes c (piece w (cut i) (cut k-cut i))
      (groupSummary U D j cut i k) := by
    intro i k le
    rw [← actual_group h start (inc.monotone le)
      (fun t g _ => no t ((inc.monotone (Nat.zero_le i)).trans g)) (clear i) (clear k)]
    exact factors i k le
  refine realized_cut (inc.comp mono) ?_
    (fun i => real _ _ (mono (Nat.lt_succ_self i)).le) entry groups
  have init := product_realizes (prefix_realizes prefixes) (real 0 (a 0) (Nat.zero_le _))
  rw [partition_word h w start,← Nat.succ_mul] at init
  have eq := piece_join w 0 (cut 0) (cut (a 0) - cut 0)
  rw [Nat.zero_add,Nat.add_sub_of_le (inc.monotone (Nat.zero_le _))] at eq
  rw [← eq] at init
  exact init

variable [Fintype Q] [Fintype C]

-- The ordinary product or a shortening with enough common factors.
def LongOutput (n : ℕ) (u : List (Block (Letter Q C r))) (g : Letter Q C r) :=
  g = (summaries u).prod ∨ ∃ x f y, f*f = f ∧ g = x * sharp good f * y ∧
    Factors x f y (summaries u) (Fintype.card Q * (n+1)^Fintype.card C + 2)

theorem propagate_covers (h : Timeline P U D m) (start : ∀ t, U t 0 = (w t,[w t]))
    (policy : ∀ t i, i < D t → LongOutput n (P t i ++ [U t i]) (U t (i+1)).1) :
    (∀ t i, CoveredList n (P t i)) ∧
      ∀ t i, i ≤ D t → Covers n (U t i).2 (U t i).1 := by
  have arrive : ∀ t, (∀ i, CoveredList n (P t i)) →
      ∀ i, i ≤ D t → Covers n (U t i).2 (U t i).1 := by
    intro t before i
    induction i with
    | zero => intro _; rw [start]; exact single_cover _
    | succ i ih =>
      intro le
      have covered : CoveredList n (P t i ++ [U t i]) := by
        intro z hz
        rcases List.mem_append.mp hz with old|new
        · exact before i z old
        obtain rfl := List.mem_singleton.mp new
        exact ih (by omega)
      rw [((h.2 t).2.flush i le).2]
      rcases policy t i le with plain|⟨x,f,y,ff,eq,parts⟩
      · rw [plain]; exact total_cover covered
      · rw [eq]; exact emission_covers ff covered parts
  have all : ∀ t i, CoveredList n (P t i) := by
    intro t
    induction t with
    | zero => intro i; simp [h.1,CoveredList]
    | succ t ih =>
      intro i
      rcases lt_trichotomy i (D t) with lt|eq|gt
      · rw [((h.2 t).2.flush i lt).1]; simp [CoveredList]
      · subst i
        rw [(h.2 t).2.keep]
        intro z hz
        rcases List.mem_append.mp hz with old|new
        · exact ih _ z old
        obtain rfl := List.mem_singleton.mp new
        exact arrive _ ih _ le_rfl
      · rw [(h.2 t).2.higher i gt]
        exact ih _
  exact ⟨all,fun t => arrive t (all t)⟩

theorem timeline_cut (h : Timeline P U D m) (start : ∀ t, U t 0 = (w t,[w t]))
    (policy : ∀ t i, i < D t → LongOutput n (P t i ++ [U t i]) (U t (i+1)).1)
    (fair : StageFair D stable m) (positive : ∀ i x y l, (w i).edge x y l → 0 < l.1.val)
    (win : AcceptFrom w n 0 p 0) :
    ∃ j < m, stable j ∧ ∃ cut : ℕ → ℕ, StrictMono cut ∧
      (∀ i ≤ j, P (cut 0) i = []) ∧ (∀ t ≥ cut 0, D t ≤ j) ∧
      (∀ t, D (cut (t+1)-1) = j) ∧ streamTest p P U D m j cut := by
  have input : ∀ t, (U t 0).2 = [w t] := fun t => by rw [start]
  obtain ⟨i,im,st,cut,inc,empty,no,events,words⟩ := stable_boundaries h fair input
  obtain ⟨all,arrive⟩ := propagate_covers h start policy
  have groups : ∀ a b, a ≤ b → Covers n (piece w (cut a) (cut b-cut a))
      (groupSummary U D i cut a b) := by
    intro a b le
    rw [← words a b le]
    exact total_cover (stream_covers (inc.monotone le) (fun t => arrive t i))
  refine ⟨i,im,st,cut,inc,empty,no,events,covered_cut (F := fun a => aggregate (P (cut 0)) m * groupSummary U D i cut 0 a) inc ?_
    (fun a b lt => groups a b lt.le) positive win⟩
  intro a
  have pref := product_covers (prefix_covers (m := m) (all (cut 0))) (groups 0 a (Nat.zero_le a))
  have eq := piece_join w 0 (cut 0) (cut a - cut 0)
  rw [Nat.zero_add,Nat.add_sub_of_le (inc.monotone (Nat.zero_le _))] at eq
  rw [partition_word h w input,← eq] at pref
  exact pref

end Parity
