module
public import Parity.StagePolicy

@[expose] public section
namespace Parity

variable {Q C : Type} {r m : ℕ} [Fintype Q] [Fintype C]

-- A strategy can keep the concrete queues as history information.
-- A round only reads the preceding queues and the current letter.
noncomputable def queues (L : ClassList (Letter Q C r) m) (R : ℕ)
    (w : ℕ → Letter Q C r) : ℕ → Buffers (Letter Q C r)
  | 0 => fun _ => []
  | t+1 => tickQueue L R (queues L R w t) (w t)

noncomputable def received (L : ClassList (Letter Q C r) m) (R : ℕ)
    (w : ℕ → Letter Q C r) (t : ℕ) := arrivals L R (queues L R w t) (w t)

noncomputable def finalStage (L : ClassList (Letter Q C r) m) (R : ℕ)
    (w : ℕ → Letter Q C r) (t : ℕ) := stopIndex L R (queues L R w t) (w t)

variable (L : ClassList (Letter Q C r) m) (R : ℕ) (w : ℕ → Letter Q C r)

theorem queues_causal {v : ℕ → Letter Q C r} {t : ℕ} (same : ∀ i < t, w i = v i) :
    queues L R w t = queues L R v t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [queues,queues,ih (fun i l => same i (by omega)),same t (by omega)]

theorem queues_ordered (t : ℕ) : inOrder L (queues L R w t) := by
  induction t with
  | zero => exact fun _ h => (h rfl).elim
  | succ t ih => exact ordered_step ih R (w t)

theorem actual_timeline : Timeline (queues L R w) (received L R w) (finalStage L R w) m :=
  ⟨fun _ => rfl,fun t => cascade_step L R (queues L R w t) (w t)⟩

theorem queue_rules (len : 3 ≤ R) :
    QueueRules (queues L R w) (received L R w) (finalStage L R w) (stableNumber L) m := by
  constructor
  · intro t i _ st ne
    obtain ⟨eq,same⟩ := queues_ordered L R w t i ne
    exact ⟨same,st _ eq⟩
  intro t i _
  exact choice_emission (L := L) (i := i) (u := queues L R w t i ++ [received L R w t i]) len

theorem retainer_fair {P : ℕ → Buffers (Letter Q C r)}
    {U : ℕ → ℕ → Block (Letter Q C r)} {D : ℕ → ℕ} {a : ℕ}
    (h : Timeline P U D m) (pos : 0 < R)
    (initial : inOrder L (P a)) (restart : ∀ t ≥ a,
      P (t+1) = tickQueue L R (P t) (w t) ∧ D t = stopIndex L R (P t) (w t)) :
    StageFair D (stableNumber L) m := by
  classical
  have all : ∀ t ≥ a, inOrder L (P t) := by
    intro t le
    induction t,le using Nat.le_induction with
    | base => exact initial
    | succ t le ih => rw [(restart t le).1]; exact ordered_step ih R _
  refine shortening_fair (a := a) h pos ?_
  intro t lo unstable
  have ne : P (t+1) (D t) ≠ [] := by rw [(h.2 t).2.keep]; simp
  refine ⟨(all (t+1) (by omega) _ ne).2,?_⟩
  obtain ⟨p,d⟩ := restart t lo
  rw [p,d,(cascade_step L R (P t) (w t)).2.keep]
  rw [d] at unstable
  intro testOK
  exact (Nat.find_spec (stop_exists L R (P t) (w t))) (Or.inr ⟨unstable,testOK⟩)

theorem queues_fair (pos : 0 < R) : StageFair (finalStage L R w) (stableNumber L) m :=
  retainer_fair L R w (actual_timeline L R w) pos (queues_ordered L R w 0)
    (fun _ _ => ⟨rfl,rfl⟩)

variable {Y : Type} {p : Q} {n : ℕ}

theorem guarded_forward (long : Fintype.card Q * (n+1)^Fintype.card C + 2 ≤ R)
    (positive : ∀ i x y l, (w i).edge x y l → 0 < l.1.val)
    (guard : Prop) (ok : guard → AcceptFrom w n 0 p 0) :
    StageFair (finalStage L R w) (stableNumber L) m ∧
    (guard → CutEvent p (queues L R w) (received L R w) (finalStage L R w) (stableNumber L) m) := by
  have fair := queues_fair L R w (by omega)
  refine ⟨fair,fun g => ?_⟩
  apply timeline_cut (actual_timeline L R w) (fun _ => rfl) _ fair positive (ok g)
  exact fun t i _ => choice_long (L := L) (i := i)
    (u := queues L R w t i ++ [received L R w t i]) long

theorem guarded_reverse [Fintype Y] {G : Y → ℕ → Y → Prop} {x : ℕ → Y}
    {P : ℕ → Buffers (Letter Q C r)} {U : ℕ → ℕ → Block (Letter Q C r)} {D : ℕ → ℕ}
    (h : Timeline P U D m) (start : ∀ t, U t 0 = (w t,[w t]))
    (rules : QueueRules P U D (stableNumber L) m)
    (fair : fairGraph G (x 0) (stableNumber L) m) (path : ∀ t, G (x t) (D t) (x (t+1)))
    (guard : Prop) (ok : guard → CutEvent p P U D (stableNumber L) m) :
    guard → AcceptFrom w (2*(m+1)*stageCost Q C r (Fintype.card Y) m) 0 p 0 :=
  fun g => cut_bound h start rules fair path (ok g)

end Parity
