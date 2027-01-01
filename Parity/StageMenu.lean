module
public import Parity.FiniteMatrices

@[expose] public section
namespace Parity

abbrev Snapshot (M : Type) := M × Bool × (M × M × M → TestState M)
variable {M : Type} [Monoid M] [DecidableEq M]

def testsFor (u : List M) : Snapshot M :=
  (u.prod,u.isEmpty,fun z => scan (listTest z.1 z.2.1 z.2.2) u)

def appendTests (s : Snapshot M) (a : M) : Snapshot M :=
  (s.1*a,false,fun z => (listTest z.1 z.2.1 z.2.2).next (s.2.2 z) a)

theorem append_tests (u : List M) (a : M) :
    appendTests (testsFor u) a = testsFor (u ++ [a]) := by
  simp [appendTests,testsFor,scan_extend]

omit [Monoid M] [DecidableEq M] in
theorem snapshot_finite [Finite M] : Finite (Snapshot M) := by
  let _ := test_finite M
  unfold Snapshot
  infer_instance

def menu {m : ℕ} (L : ClassList M m) (stable : ℕ → Prop) (reduce : M → M)
    (i : ℕ) (s : Snapshot M) (out : Option M) :=
  if L.rank s.1 = i then
    out = none ∨ (¬ stable i ∧ ∃ x f y, L.rank f = i ∧ f*f = f ∧
      (listTest x f y).test (s.2.2 (x,f,y)) = true ∧ out = some (x * reduce f * y))
  else out = some s.1

instance menu_decidable [Fintype M] {m : ℕ} (L : ClassList M m)
    (stable : ℕ → Prop) [DecidablePred stable] (reduce : M → M)
    (i : ℕ) (s : Snapshot M) (out : Option M) :
    Decidable (menu L stable reduce i s out) := by
  unfold menu
  infer_instance

variable {Q C : Type} {r i m R : ℕ} {L : ClassList (Letter Q C r) m}
    [DecidableEq (Letter Q C r)] {u : List (Letter Q C r)} {z : Letter Q C r}

def permitted (L : ClassList (Letter Q C r) m) (i : ℕ)
    (u : List (Letter Q C r)) (out : Option (Letter Q C r)) :=
  menu L (stableNumber L) (sharp good) i (testsFor u) out

theorem keep_iff : permitted L i u none ↔ L.rank u.prod = i := by
  unfold permitted menu
  split
  · exact iff_of_true (Or.inl rfl) (by assumption)
  · exact iff_of_false (by simp) (by assumption)

theorem send_iff : permitted L i u (some z) ↔
    (L.rank u.prod ≠ i ∧ z = u.prod) ∨
    (L.rank u.prod = i ∧ ¬ stableNumber L i ∧ ShortChoice 3 u z) := by
  unfold permitted menu
  change (if L.rank u.prod = i then _ else some z = some u.prod) ↔ _
  split
  · rename_i eq
    constructor
    · rintro (bad|⟨ns,x,f,y,atI,ff,test,he⟩)
      · contradiction
      obtain ⟨a,b⟩ := (L.same _ _).mp (atI.trans eq.symm)
      exact Or.inr ⟨eq,ns,x,f,y,ff,a,b,(list_test_all ff u).mp test,Option.some.inj he⟩
    rintro (⟨ne,_⟩|⟨_,ns,x,f,y,ff,a,b,parts,h⟩)
    · contradiction
    exact Or.inr ⟨ns,x,f,y,((L.same _ _).mpr ⟨a,b⟩).trans eq,ff,
      (list_test_all ff u).mpr parts,congrArg some h⟩
  · rename_i ne
    simp [ne]

theorem policy_permitted (len : 3 ≤ R) (h : sendNow L R i u) :
    permitted L i u (some (choiceAt L R i u)) := by
  rw [send_iff]
  rcases choice_spec L R i u with ⟨e,no⟩|⟨⟨x,f,y,ff,a,b,parts,out⟩,eq,ns⟩
  · exact Or.inl ⟨fun g => no ⟨g,h.resolve_left (not_not.mpr g)⟩,e⟩
  obtain ⟨p,q,xs,eq',hx,hy,l,all⟩ := parts
  exact Or.inr ⟨eq,ns,x,f,y,ff,a,b,⟨p,q,xs,eq',hx,hy,len.trans l,all⟩,out⟩

theorem permitted_later [Finite Q] [Finite C] (h : permitted L i u (some z))
    (here : i ≤ L.rank u.prod) : i < L.rank z := by
  rcases send_iff.mp h with ⟨ne,rfl⟩|⟨eq,ns,x,f,y,ff,a,b,_,rfl⟩
  · exact lt_of_le_of_ne here (Ne.symm ne)
  have atI := ((L.same _ _).mpr ⟨a,b⟩).trans eq
  have drop := later_class ff (mt (stable_number_iff atI).mpr ns) x y
  rw [← atI]
  exact L.later _ _ drop.1 drop.2

variable {P : ℕ → Buffers (Letter Q C r)} {U : ℕ → ℕ → Block (Letter Q C r)}
    {D : ℕ → ℕ}

def LegalQueues (L : ClassList (Letter Q C r) m)
    (P : ℕ → Buffers (Letter Q C r)) (U : ℕ → ℕ → Block (Letter Q C r)) (D : ℕ → ℕ) :=
  Timeline P U D m ∧
    (∀ t i, i < D t → permitted L i (summaries (P t i ++ [U t i])) (some (U t (i+1)).1)) ∧
    ∀ t, permitted L (D t) (summaries (P t (D t) ++ [U t (D t)])) none

variable [Fintype Q] [Fintype C]

theorem legal_order (h : LegalQueues L P U D) (t : ℕ) : inOrder L (P t) := by
  induction t with
  | zero => exact fun i ne => (ne (h.1.1 i)).elim
  | succ t ih =>
    have arr : ∀ i ≤ D t, i ≤ L.rank (U t i).1 := by
      intro i
      induction i with
      | zero => exact fun _ => Nat.zero_le _
      | succ i hyp =>
        intro lt
        exact permitted_later (h.2.1 t i lt) ((hyp (by omega)).trans
          (member_rank L (by simp [summaries])))
    intro i nz
    have step := (h.1.2 t).2
    rcases lt_trichotomy i (D t) with lt|eq|gt
    · exact (nz (step.flush i lt).1).elim
    · subst i
      rw [step.keep]
      have e := keep_iff.mp (h.2.2 t)
      refine ⟨e,current_class ?_ e⟩
      intro x hx
      have mem : x ∈ summaries (P t (D t)) ++ [(U t (D t)).1] := by simpa [summaries] using hx
      rcases List.mem_append.mp mem with old|new
      · have ne : P t (D t) ≠ [] := by intro emp; simp [emp,summaries] at old
        obtain ⟨eq,same⟩ := ih _ ne
        exact (((L.same _ _).mpr ⟨same x old,prod_below old⟩).trans eq).ge
      obtain rfl := List.mem_singleton.mp new
      exact arr _ le_rfl
    · rw [step.higher i gt] at nz ⊢
      exact ih i nz

theorem legal_rules (h : LegalQueues L P U D) : QueueRules P U D (stableNumber L) m := by
  constructor
  · intro t i _ st ne
    obtain ⟨e,s⟩ := legal_order h t i ne
    exact ⟨s,st _ e⟩
  intro t i lt
  rcases send_iff.mp (h.2.1 t i lt) with ⟨_,p⟩|⟨_,ns,x,f,y,ff,_,_,parts,eq⟩
  · exact ⟨fun _ => p,Or.inl p⟩
  exact ⟨fun s => (ns s).elim,Or.inr ⟨x,f,y,ff,eq,parts⟩⟩

theorem policy_legal (L : ClassList (Letter Q C r) m) (w : ℕ → Letter Q C r) (len : 3 ≤ R) :
    LegalQueues L (queues L R w) (received L R w) (finalStage L R w) := by
  classical
  refine ⟨actual_timeline L R w,fun t i lt => ?_,fun t => ?_⟩
  · have s : sendNow L R i (fullList L R (queues L R w t) (w t) i) :=
      not_not.mp (Nat.find_min (stop_exists L R (queues L R w t) (w t)) lt)
    exact policy_permitted len s
  apply keep_iff.mpr
  have h := Nat.find_spec (stop_exists L R (queues L R w t) (w t))
  exact by_contra fun ne => h (Or.inl ne)

theorem fair_resumption {w : ℕ → Letter Q C r} {a : ℕ} (h : LegalQueues L P U D)
    (restart : ∀ t ≥ a, P (t+1) = tickQueue L 3 (P t) (w t) ∧
      D t = stopIndex L 3 (P t) (w t)) : StageFair D (stableNumber L) m :=
  retainer_fair L 3 w h.1 (by decide) (legal_order h a) restart

theorem guarded_extraction [DecidableEq Q] [DecidableEq C] {Y : Type} [Fintype Y]
    {G : Y → ℕ → Y → Prop} {x : ℕ → Y} {w : ℕ → Letter Q C r} {p : Q}
    (h : LegalQueues L P U D) (start : ∀ t, U t 0 = (w t,[w t]))
    (fair : fairGraph G (x 0) (stableNumber L) m) (path : ∀ t, G (x t) (D t) (x (t+1)))
    (guard : Prop) (ok : guard → CutEvent p P U D (stableNumber L) m) :
    guard → AcceptFrom w (derivedBound Q C r (Fintype.card Y) m) 0 p 0 := by
  rw [derived_bound]
  exact guarded_reverse L w h.1 start (legal_rules h) fair path guard ok

end Parity
