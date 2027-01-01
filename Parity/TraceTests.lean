module
public import Parity.Infinite

@[expose] public section
namespace Parity

-- The two reports are non-destructive. A finite delay is chosen after
-- the two blocks. An infinite delay has no success witness.
def Pad (x y ε n : ℕ) := ∃ t : ℕ, x + t ≤ n ∧ n < y + t + ε

theorem pad_iff (x y ε n : ℕ) : Pad x y ε n ↔ x ≤ n ∧ x < y + ε := by
  unfold Pad
  constructor
  · rintro ⟨t,h,l⟩
    omega
  · rintro ⟨h,l⟩
    exact ⟨n-x,by omega,by omega⟩

theorem weak_pair (x y n : ℕ) :
    Pad x y 1 n ∧ Pad y x 1 n ↔ x = y ∧ x ≤ n := by
  rw [pad_iff,pad_iff]
  omega

theorem strict_pair (x y n : ℕ) :
    Pad x y 0 n ∨ Pad y x 0 n ↔ x ≠ y ∧ min x y ≤ n := by
  rw [pad_iff,pad_iff]
  omega

-- Each instruction gives its next control and unit updates as a function
-- of the current location and the zero flags. None denotes a halt.
structure Program (Q : Type) (k : ℕ) where
  start : Q
  event : Q → Bool
  next : Q → (Fin k → Bool) → Option (Q × (Fin k → Fin 3))
  safe : ∀ q z q' u, next q z = some (q',u) → ∀ j, u j = 2 → z j = false

abbrev Record (Q : Type) (k : ℕ) := Q × (Fin k → ℕ)
variable {Q : Type} {k n m : ℕ}

def instruction (P : Program Q k) (c : Record Q k) :=
  P.next c.1 (fun j => decide (c.2 j = 0))

def beforeBlock (c : Record Q k) (u : Fin k → Fin 3) (j : Fin k) :=
  c.2 j + if u j = 1 then 1 else 0

def afterBlock (c : Record Q k) (u : Fin k → Fin 3) (j : Fin k) :=
  c.2 j + if u j = 2 then 1 else 0

def advanceRecord (P : Program Q k) (c : Record Q k) : Record Q k :=
  match instruction P c with
  | none => c
  | some (q,u) => (q,fun j => beforeBlock c u j - if u j = 2 then 1 else 0)

-- The sequence stutters after halt. "Live" below excludes any trace
-- taking an instruction at or beyond halt.
def computation (P : Program Q k) : ℕ → Record Q k
  | 0 => (P.start,0)
  | i+1 => advanceRecord P (computation P i)

def Live (P : Program Q k) (m : ℕ) :=
  ∀ i < m, instruction P (computation P i) ≠ none

def EventAt (P : Program Q k) (m : ℕ) :=
  Live P m ∧ P.event (computation P m).1 = true

structure Display (Q : Type) (k : ℕ) where
  time : ℕ
  line : ℕ → Record Q k
  op : ℕ → Fin k → Fin 3

def SyntaxOK (P : Program Q k) (w : Display Q k) :=
  w.line 0 = (P.start,0) ∧ ∀ i < w.time,
    instruction P (w.line i) = some ((w.line (i+1)).1,w.op i)

def checkedX (w : Display Q k) (i : ℕ) := beforeBlock (w.line i) (w.op i)
def checkedY (w : Display Q k) (i : ℕ) := afterBlock (w.line (i+1)) (w.op i)

def Accurate (w : Display Q k) (m : ℕ) :=
  ∀ i < m, ∀ j, checkedX w i j = checkedY w i j

def alternateChecks (P : Program Q k) (w : Display Q k) (n : ℕ) :=
  SyntaxOK P w ∧ P.event (w.line w.time).1 = true ∧ w.time ≤ n ∧
    ∀ i < w.time, ∀ j, Pad (checkedX w i j) (checkedY w i j) 1 n ∧
      Pad (checkedY w i j) (checkedX w i j) 1 n

def errorChecks (P : Program Q k) (w : Display Q k) (n : ℕ) :=
  ¬ SyntaxOK P w ∨ w.time ≤ n ∨
    ∃ i < w.time, ∃ j, Pad (checkedX w i j) (checkedY w i j) 0 n ∨
      Pad (checkedY w i j) (checkedX w i j) 0 n

variable {P : Program Q k} {w : Display Q k}

theorem register_bound (P : Program Q k) (i : ℕ) (j : Fin k) : (computation P i).2 j ≤ i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [computation,advanceRecord]
    split
    · omega
    · dsimp only [beforeBlock]
      split_ifs <;> omega

theorem accurate_prefix (syntaxOK : SyntaxOK P w) (len : m ≤ w.time) (ok : Accurate w m) :
    w.line m = computation P m ∧ Live P m := by
  induction m with
  | zero => exact ⟨syntaxOK.1,fun _ e => (Nat.not_lt_zero _ e).elim⟩
  | succ i ih =>
    obtain ⟨same,live⟩ := ih (by omega) (fun l h => ok l (by omega))
    have s := syntaxOK.2 i len
    constructor
    · rw [computation,← same,advanceRecord,s]
      refine Prod.ext rfl (funext fun j => ?_)
      have z := ok i (by omega) j
      unfold checkedX checkedY afterBlock at z
      dsimp only
      omega
    intro a l
    rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl|lt
    · rw [← same,s]; simp
    exact live a lt

theorem adjusted_bound (s : SyntaxOK P w) {i : ℕ} (lt : i < w.time)
    (ok : Accurate w i) (j : Fin k) : checkedX w i j ≤ i+1 := by
  have h := (accurate_prefix s lt.le ok).1
  rw [checkedX,h,beforeBlock]
  have := register_bound P i j
  split <;> omega

theorem genuine_display (P : Program Q k) (live : Live P m) :
    ∃ w, w.time = m ∧ SyntaxOK P w ∧ Accurate w m := by
  let u := fun i => ((instruction P (computation P i)).getD (P.start,0)).2
  let v : Display Q k := ⟨m,computation P,u⟩
  refine ⟨v,rfl,⟨rfl,?_⟩,?_⟩
  · intro i l
    change instruction P (computation P i) = some ((computation P (i+1)).1,u i)
    cases eq : instruction P (computation P i) with
    | none => exact (live i l eq).elim
    | some x => simp [computation,advanceRecord,eq,u]
  intro i l j
  change beforeBlock (computation P i) (u i) j = afterBlock (computation P (i+1)) (u i) j
  cases eq : instruction P (computation P i) with
  | none => exact (live i l eq).elim
  | some x =>
    have pos : x.2 j = 2 → (computation P i).2 j ≠ 0 := by
      intro a
      exact of_decide_eq_false (P.safe _ _ _ _ eq j a)
    simp only [computation,advanceRecord,eq,u,Option.getD_some,afterBlock,beforeBlock]
    split_ifs <;> omega

theorem event_test_iff (P : Program Q k) (w : Display Q k) (n : ℕ) :
    alternateChecks P w n ↔ SyntaxOK P w ∧ Accurate w w.time ∧ EventAt P w.time ∧ w.time ≤ n := by
  constructor
  · rintro ⟨s,e,l,h⟩
    have a : Accurate w w.time := fun i b j => ((weak_pair ..).mp (h i b j)).1
    obtain ⟨eq,live⟩ := accurate_prefix s le_rfl a
    exact ⟨s,a,⟨live,by rw [← eq]; exact e⟩,l⟩
  rintro ⟨s,a,⟨_,e⟩,l⟩
  refine ⟨s,by rwa [(accurate_prefix s le_rfl a).1],l,fun i b j => (weak_pair ..).mpr
    ⟨a i b j,(adjusted_bound s b (fun t h => a t (by omega)) j).trans (by omega)⟩⟩

theorem event_stabilizes (P : Program Q k) :
    (∃ b, ∀ n ≥ b, ∀ w, alternateChecks P w n ↔ alternateChecks P w b) ↔
      ∃ b, ∀ m, EventAt P m → m ≤ b := by
  constructor
  · rintro ⟨b,h⟩
    refine ⟨b,fun m e => ?_⟩
    obtain ⟨v,t,s,a⟩ := genuine_display P e.1
    have p := (event_test_iff P v (max m b)).mpr ⟨s,by rwa [t],by rwa [t],by omega⟩
    have := ((event_test_iff P v b).mp ((h _ (le_max_right m b) v).mp p)).2.2.2
    omega
  rintro ⟨b,h⟩
  refine ⟨b,fun n l w => ?_⟩
  rw [event_test_iff,event_test_iff]
  exact ⟨fun z => ⟨z.1,z.2.1,z.2.2.1,h _ z.2.2.1⟩,
    fun z => ⟨z.1,z.2.1,z.2.2.1,z.2.2.2.trans l⟩⟩

theorem error_test_iff (s : SyntaxOK P w) (n : ℕ) :
    errorChecks P w n ↔ w.time ≤ n ∨
    ∃ i < w.time, ∃ j, checkedX w i j ≠ checkedY w i j ∧
      min (checkedX w i j) (checkedY w i j) ≤ n := by
  simp only [errorChecks,s,not_true_eq_false,false_or,strict_pair]

theorem error_halt_bound (halt : instruction P (computation P n) = none) (w : Display Q k) :
    errorChecks P w n := by
  classical
  by_cases s : SyntaxOK P w
  · rw [error_test_iff s]
    by_cases l : w.time ≤ n
    · exact Or.inl l
    right
    have failure : ¬ Accurate w n := by
      intro a
      have c := (accurate_prefix s (by omega) a).1
      have e := s.2 n (by omega)
      rw [c,halt] at e
      contradiction
    unfold Accurate at failure
    push Not at failure
    let i := Nat.find failure
    obtain ⟨lt,j,bad⟩ := Nat.find_spec failure
    have initial : Accurate w i := by
      intro a b z
      exact by_contra fun ne => Nat.find_min failure b ⟨b.trans lt,z,ne⟩
    have bound := adjusted_bound s (i := i) (by unfold i; omega) initial j
    exact ⟨i,by unfold i; omega,j,bad,(min_le_left _ _).trans (bound.trans lt)⟩
  exact Or.inl s

theorem uniform_error_iff (P : Program Q k) :
    (∃ n, ∀ w, errorChecks P w n) ↔ ∃ h, instruction P (computation P h) = none := by
  constructor
  · rintro ⟨n,h⟩
    by_contra bad
    push Not at bad
    obtain ⟨w,l,s,a⟩ := genuine_display P (m := n+1) (fun i _ => bad i)
    rcases (error_test_iff s n).mp (h w) with small|⟨i,hi,j,e,_⟩
    · omega
    · exact e (a i (by omega) j)
  rintro ⟨n,halt⟩
  exact ⟨n,error_halt_bound halt⟩

end Parity
