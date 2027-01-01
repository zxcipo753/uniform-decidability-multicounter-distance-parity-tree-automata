module
public import Parity.StageBounds

@[expose] public section
namespace Parity

variable {X M Q C : Type} {r m j : ℕ} {D : ℕ → ℕ} {stable : ℕ → Prop}

theorem stored {P : ℕ → Buffers M} {U : ℕ → ℕ → Block M} (h : Timeline P U D m)
    (j : ℕ) (H : Block M → Prop) (arrival : ∀ t, j ≤ D t → H (U t j)) :
    ∀ t, ∀ z ∈ P t j, H z := by
  intro t
  induction t with
  | zero => simp [h.1]
  | succ t ih =>
    rcases lt_trichotomy j (D t) with lt|eq|gt
    · simp [((h.2 t).2.flush j lt).1]
    · subst j
      rw [(h.2 t).2.keep]
      intro z mem
      rcases List.mem_append.mp mem with old|new
      · exact ih z old
      obtain rfl := List.mem_singleton.mp new
      exact arrival t le_rfl
    · rw [(h.2 t).2.higher j gt]
      exact ih

variable [Fintype X] [Finite Q] [Finite C] {x : ℕ → X} {G : X → ℕ → X → Prop}
    {P : ℕ → Buffers (Letter Q C r)} {U : ℕ → ℕ → Block (Letter Q C r)}
    {w : ℕ → Letter Q C r}

theorem stage_realization (h : Timeline P U D m) (start : ∀ t, U t 0 = (w t,[w t]))
    (rules : QueueRules P U D stable m) (fair : fairGraph G (x 0) stable m)
    (path : ∀ t, G (x t) (D t) (x (t+1))) (i : ℕ) :
    ∀ t, i ≤ D t → Realizes (stageCost Q C r (Fintype.card X) i) (U t i).2 (U t i).1 := by
  induction i with
  | zero =>
    intro t _
    rw [start]
    simpa [stageCost] using single_real (w t)
  | succ i ih =>
    intro t lt
    have jm : i < m := lt.trans (h.2 t).1.le
    have prev : RealList (stageCost Q C r (Fintype.card X) i) (P t i) :=
      stored h i (fun b => Realizes _ b.2 b.1) ih t
    have output := rules.2 t i lt
    rw [((h.2 t).2.flush i lt).2,stageCost,pow_succ',← stageCost]
    apply emission_bound prev (ih t (by omega)) _ output.2
    by_cases st : stable i
    · exact Or.inr ⟨rules.1 t i (by omega) st,output.1 st⟩
    exact Or.inl (pending_size h fair path (by omega) st t)

theorem retained_realization (h : Timeline P U D m) (start : ∀ t, U t 0 = (w t,[w t]))
    (rules : QueueRules P U D stable m) (fair : fairGraph G (x 0) stable m)
    (path : ∀ t, G (x t) (D t) (x (t+1))) {t i : ℕ} (lt : i < m)
    {a v b : List (Block (Letter Q C r))} (eq : P t i = a ++ v ++ b) :
    Realizes (stageCost Q C r (Fintype.card X) m) (dataOf v) (summaries v).prod := by
  have prev : RealList (stageCost Q C r (Fintype.card X) i) (P t i) :=
    stored h i (fun z => Realizes _ z.2 z.1) (stage_realization h start rules fair path i) t
  have alt : (P t i).length ≤ Fintype.card X ∨
      uniformClass (summaries (P t i)) ∧ StableAt (summaries (P t i)).prod := by
    by_cases st : stable i
    · by_cases emp : P t i = []
      · exact Or.inl (by simp [emp])
      exact Or.inr (rules.1 t i lt st emp)
    exact Or.inl (pending_size h fair path lt st t)
  refine realizes_mono (queue_factor_bound prev eq alt) ?_
  unfold stageCost
  apply le_trans _ (Nat.pow_le_pow_right (by unfold baseCost; omega) lt)
  rw [pow_succ']
  exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

def CutEvent (p : Q) (P : ℕ → Buffers (Letter Q C r)) (U : ℕ → ℕ → Block (Letter Q C r))
    (D : ℕ → ℕ) (stable : ℕ → Prop) (m : ℕ) :=
  ∃ j < m, stable j ∧ ∃ cut : ℕ → ℕ, StrictMono cut ∧
    (∀ i ≤ j, P (cut 0) i = []) ∧ (∀ t ≥ cut 0, D t ≤ j) ∧
    (∀ t, D (cut (t+1)-1) = j) ∧ streamTest p P U D m j cut

theorem cut_bound {p : Q} (h : Timeline P U D m) (start : ∀ t, U t 0 = (w t,[w t]))
    (rules : QueueRules P U D stable m) (fair : fairGraph G (x 0) stable m)
    (path : ∀ t, G (x t) (D t) (x (t+1))) (win : CutEvent p P U D stable m) :
    AcceptFrom w (2*(m+1)*stageCost Q C r (Fintype.card X) m) 0 p 0 := by
  obtain ⟨i,lt,_,cut,inc,empty,no,events,test⟩ := win
  have clear : ∀ a, pending (P (cut a)) i = [] := by
    rintro (_|a)
    · suffices ∀ k ≤ i, pending (P (cut 0)) k = [] from this i le_rfl
      intro k
      induction k with
      | zero => exact fun _ => rfl
      | succ k ih =>
        intro u
        rw [pending,empty k (by omega),ih (by omega)]
        rfl
    · have pos : cut a < cut (a+1) := inc (Nat.lt_succ_self a)
      have e := cascade_prefix (h.2 (cut (a+1)-1)).2 (events a).ge
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ cut (a+1))] at e
  apply stream_sound h (fun t => by rw [start]) inc clear no _ _ test
  · exact fun k l => retained_realization h start rules fair path (t := cut 0)
      l (a := []) (b := []) (by simp)
  intro a b le
  apply retained_realization h start rules fair path (t := cut b) lt
    (a := P (cut a) i) (b := [])
  rw [List.append_nil]
  exact retained h (inc.monotone le) (fun t g _ => no t ((inc.monotone (Nat.zero_le _)).trans g))

end Parity
