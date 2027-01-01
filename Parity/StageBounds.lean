module
public import Parity.QueueProducts

@[expose] public section
namespace Parity

variable {M X : Type} {m j n r : ℕ} {D : ℕ → ℕ} {stable : ℕ → Prop}

theorem queue_length {P : ℕ → Buffers M} {U : ℕ → ℕ → Block M}
    (h : Timeline P U D m) (t j : ℕ) :
    (P (t+1) j).length = updateCounter
      (if j < D t then 2 else if j = D t then 1 else 0) (P t j).length := by
  rcases lt_trichotomy j (D t) with lt|eq|gt
  · simp [lt,((h.2 t).2.flush j lt).1,updateCounter]
  · subst j
    simp [(h.2 t).2.keep,updateCounter]
  · simp [gt.ne',Nat.not_lt_of_ge gt.le,(h.2 t).2.higher j gt,updateCounter]

-- The event on a round is its greatest stage reached. Fairness must
-- hold for all paths of the graph, including paths going round cycles.
def fairGraph (G : X → ℕ → X → Prop) (s : X) (stable : ℕ → Prop) (m : ℕ) :=
  ∀ (x : ℕ → X) (d : ℕ → ℕ), x 0 = s → (∀ i, G (x i) (d i) (x (i+1))) → StageFair d stable m

theorem pending_size [Fintype X] {P : ℕ → Buffers M} {U : ℕ → ℕ → Block M}
    {G : X → ℕ → X → Prop} {x : ℕ → X} (h : Timeline P U D m)
    (fair : fairGraph G (x 0) stable m) (path : ∀ i, G (x i) (D i) (x (i+1)))
    (jm : j < m) (unstable : ¬ stable j) (t : ℕ) : (P t j).length ≤ Fintype.card X := by
  let a := fun v : ℕ => if j < v then (2 : Fin 3) else if j = v then 1 else 0
  have law : Streett G (x 0) (fun v => a v = 1) (fun v => a v = 2) := by
    intro y u init p often b
    have any : Often (fun i => j ≤ u i) := by
      intro l
      obtain ⟨i,lo,e⟩ := often l
      refine ⟨i,lo,?_⟩
      dsimp only [a] at e ⊢
      split_ifs at e <;> omega
    obtain ⟨i,lo,g⟩ := fair y u init p j jm unstable any b
    exact ⟨i,lo,by simp [a,g]⟩
  exact finite_streett_cap (z := fun i => (P i j).length) a law path
    (by simp [h.1]) (fun i => queue_length h i j) t

-- This criterion permits any earlier finite history.
theorem fair_after {P : ℕ → Buffers M} {U : ℕ → ℕ → Block M}
    (h : Timeline P U D m) {a : ℕ} (bounded : ∀ i < m, ¬ stable i →
      ∃ k, ∀ t ≥ a, i = D t → (P (t+1) i).length ≤ k) : StageFair D stable m := by
  intro i im unst hit
  by_contra bad
  obtain ⟨l,last⟩ := no_often bad
  obtain ⟨k,lim⟩ := bounded i im unst
  have high : ∀ b, ∃ t ≥ max a l, b ≤ (P t i).length := by
    intro b
    induction b with
    | zero => exact ⟨_,le_rfl,Nat.zero_le _⟩
    | succ b ih =>
      obtain ⟨t,lo,g⟩ := ih
      obtain ⟨u,tu,v⟩ := hit t
      have eq : i = D u := le_antisymm v (le_of_not_gt (last u (by omega)))
      have le : (P t i).length ≤ (P u i).length := by
        rw [retained h tu (fun s low _ => le_of_not_gt (last s (by omega))),List.length_append]
        omega
      refine ⟨u+1,by omega,?_⟩
      rw [eq,(h.2 u).2.keep,List.length_append,List.length_singleton,← eq]
      omega
  obtain ⟨t,lo,g⟩ := high k
  obtain ⟨u,tu,v⟩ := hit t
  have eq : i = D u := le_antisymm v (le_of_not_gt (last u (by omega)))
  have le : (P t i).length ≤ (P u i).length := by
    rw [retained h tu (fun s low _ => le_of_not_gt (last s (by omega))),List.length_append]
    omega
  have bound := lim u (by omega) eq
  rw [eq,(h.2 u).2.keep,List.length_append,List.length_singleton,← eq] at bound
  omega

def eligible [Monoid M] (u : List M) (n : ℕ) :=
  ∃ x f y, f*f = f ∧ Below f u.prod ∧ Below u.prod f ∧ Factors x f y u n

theorem shortening_fair [Monoid M] [Finite M] {P : ℕ → Buffers M} {U : ℕ → ℕ → Block M}
    (h : Timeline P U D m) {a : ℕ} (pos : 0 < n)
    (keep : ∀ t ≥ a, ¬ stable (D t) →
      uniformClass (summaries (P (t+1) (D t))) ∧ ¬ eligible (summaries (P (t+1) (D t))) n) :
    StageFair D stable m := by
  apply fair_after (a := a) h
  intro i _ unst
  refine ⟨Nat.card M ^ 2 * n + 2,fun t lo eq => ?_⟩
  subst i
  obtain ⟨same,no⟩ := keep t lo unst
  by_contra! high
  exact no (queue_trigger same pos (by simpa [summaries] using high.le))

variable {Q C : Type} {P : ℕ → Buffers (Letter Q C r)} {U : ℕ → ℕ → Block (Letter Q C r)}
    {w : ℕ → Letter Q C r}

noncomputable def baseCost (Q C : Type) (r q : ℕ) :=
  max (3*(q+1)) (5^(Nat.card (Letter Q C r)^2)+1)

noncomputable def stageCost (Q C : Type) (r q i : ℕ) := baseCost Q C r q ^ i

def Emitted (u : List (Block (Letter Q C r))) (z : Letter Q C r) :=
  z = (summaries u).prod ∨ ∃ x f y,
    f*f = f ∧ z = x * sharp good f * y ∧ Factors x f y (summaries u) 3

-- The class and emission conditions are local invariants of the stage rules.
def QueueRules (P : ℕ → Buffers (Letter Q C r)) (U : ℕ → ℕ → Block (Letter Q C r))
    (D : ℕ → ℕ) (stable : ℕ → Prop) (m : ℕ) :=
  (∀ t i, i < m → stable i → P t i ≠ [] →
    uniformClass (summaries (P t i)) ∧ StableAt (summaries (P t i)).prod) ∧
  ∀ t i, i < D t →
    (stable i → (U t (i+1)).1 = (summaries (P t i ++ [U t i])).prod) ∧
    Emitted (P t i ++ [U t i]) (U t (i+1)).1

variable [Finite Q] [Finite C] {q : ℕ}

theorem queue_factor_bound {L a v b : List (Block (Letter Q C r))}
    (real : RealList n L) (eq : L = a ++ v ++ b)
    (alt : L.length ≤ q ∨ (uniformClass (summaries L) ∧ StableAt (summaries L).prod)) :
    Realizes ((baseCost Q C r q - 1)*n) (dataOf v) (summaries v).prod := by
  rcases alt with small|⟨same,st⟩
  · have hv : RealList n v := fun z m => real z (by simp [eq,m])
    apply realizes_mono (total_real hv)
    apply Nat.mul_le_mul_right
    simp only [eq,List.length_append] at small
    unfold baseCost
    omega
  · apply realizes_mono (stable_factor same st real eq)
    apply Nat.mul_le_mul_right
    unfold baseCost
    omega

theorem emission_bound {L : List (Block (Letter Q C r))} {u : Block (Letter Q C r)}
    {z : Letter Q C r} (real : RealList n L) (last : Realizes n u.2 u.1)
    (choice : L.length ≤ q ∨
      ((L ≠ [] → uniformClass (summaries L) ∧ StableAt (summaries L).prod) ∧
        z = (summaries (L ++ [u])).prod)) (out : Emitted (L ++ [u]) z) :
    Realizes (baseCost Q C r q * n) (dataOf (L ++ [u])) z := by
  classical
  have all : RealList n (L ++ [u]) := by
    intro b hb
    rcases List.mem_append.mp hb with h|h
    · exact real b h
    · obtain rfl := List.mem_singleton.mp h
      exact last
  rcases choice with small|⟨st,eq⟩
  · rcases out with plain|⟨x,f,y,ff,eq,parts⟩
    · rw [plain]
      apply realizes_mono (total_real all)
      apply Nat.mul_le_mul_right
      rw [List.length_append,List.length_singleton]
      unfold baseCost
      omega
    rw [eq]
    exact realizes_mono (emission_realizes all ((list_test_all ff _).mpr parts)
      (by simpa using Nat.succ_le_succ small : (L++[u]).length ≤ q+1))
      (Nat.mul_le_mul_right n (le_max_left _ _))
  · have alt : L.length ≤ q ∨ (uniformClass (summaries L) ∧ StableAt (summaries L).prod) :=
      if e : L = [] then Or.inl (by simp [e]) else Or.inr (st e)
    have g := queue_factor_bound (a := []) (b := []) (v := L) real (by simp) alt
    have h := product_realizes g last
    rw [show (baseCost Q C r q - 1)*n + n = baseCost Q C r q * n by
      rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by unfold baseCost; omega)]] at h
    rw [eq]
    simpa [dataOf,summaries] using h

end Parity
