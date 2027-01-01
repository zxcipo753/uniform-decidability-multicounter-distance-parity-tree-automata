module
public import Parity.Recurrence

@[expose] public section
namespace Parity

variable {X Y : Type} {u : ℕ → Fin 3} {z : ℕ → ℕ}

theorem bounded_streett {b : ℕ} (step : ∀ i, z (i+1) = updateCounter (u i) (z i))
    (cap : ∀ i, z i ≤ b) (inc : Often (fun i => u i = 1)) :
    Often (fun i => u i = 2) := by
  by_contra bad
  obtain ⟨a,h⟩ := no_often bad
  obtain ⟨l,eq⟩ := constant_tail (fun i => b - z (a+i)) (by
    intro i
    rw [← Nat.add_assoc,step,updateCounter,ite_eq_right (h _ (by omega))]
    split <;> omega)
  obtain ⟨i,lo,hit⟩ := inc (a+l)
  have e := eq (i-(a+l))
  have f := eq (i+1-(a+l))
  rw [show a+(l+(i-(a+l))) = i by omega] at e
  rw [show a+(l+(i+1-(a+l))) = i+1 by omega] at f
  have up : z (i+1) = z i + 1 := by simp [step,hit,updateCounter]
  have := cap (i+1)
  omega

theorem increment_source (zero : z 0 = 0) (step : ∀ i, z (i+1) = updateCounter (u i) (z i))
    (n j : ℕ) (small : j < z n) :
    ∃ i < n, z i = j ∧ u i = 1 ∧ ∀ l, i ≤ l → l < n → u l ≠ 2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [step,updateCounter] at small
    split at small
    · omega
    rename_i ne
    by_cases less : j < z n
    · obtain ⟨i,lt,e,h,q⟩ := ih less
      refine ⟨i,by omega,e,h,fun l g v => ?_⟩
      rcases (Nat.le_of_lt_succ v).eq_or_lt with rfl|le
      · exact ne
      · exact q l g le
    split at small
    · exact ⟨n,by omega,by omega,by assumption,fun l g v => (show l = n by omega).symm ▸ ne⟩
    omega

theorem finite_streett_cap [Fintype X] {G : X → Y → X → Prop} {x : ℕ → X}
    {v : ℕ → Y} (action : Y → Fin 3)
    (law : Streett G (x 0) (fun a => action a = 1) (fun a => action a = 2))
    (path : ∀ i, G (x i) (v i) (x (i+1))) (zero : z 0 = 0)
    (step : ∀ i, z (i+1) = updateCounter (action (v i)) (z i)) (n : ℕ) :
    z n ≤ Fintype.card X := by
  choose f lt level hit clear using fun j : Fin (z n) =>
    increment_source zero step n j j.isLt
  have inject : Function.Injective (fun j => x (f j)) := by
    intro i j eq
    rcases lt_trichotomy (f i) (f j) with l|l|l
    · exact (fair_cycle law rfl path l eq (hit i)
        (fun k a b => clear i k a (b.trans (lt j)))).elim
    · exact Fin.ext ((level i).symm.trans ((congrArg z l).trans (level j)))
    · exact (fair_cycle law rfl path l eq.symm (hit j)
        (fun k a b => clear j k a (b.trans (lt i)))).elim
  simpa using Fintype.card_le_of_injective _ inject

variable {k d : ℕ} {S Q O R : Type}
abbrev Symbol (k d : ℕ) := Fin (d+1) × (Fin k → Fin 3)

def balanced (w : ℕ → Symbol k d) :=
  ∀ j, Often (fun i => (w i).2 j = 1) → Often (fun i => (w i).2 j = 2)

def envTest (s : Finset (Symbol k d)) :=
  (∃ x ∈ s, x.1.val % 2 = 0 ∧ ∀ y ∈ s, y.1.val ≤ x.1.val) ∧
  ∀ j, (∃ x ∈ s, x.2 j = 1) → ∃ x ∈ s, x.2 j = 2

instance decideEnvTest : DecidablePred (envTest (k := k) (d := d)) := by
  intro s
  unfold envTest
  infer_instance

theorem env_test_iff (w : ℕ → Symbol k d) :
    envTest (recurrent w) ↔ Wins (fun i => (w i).1.val) ∧ balanced w := by
  unfold envTest balanced
  refine and_congr (recurrent_wins w (fun x => x.1.val)).symm (forall_congr' fun j => ?_)
  exact imp_congr (often_recurrent w (fun x => x.2 j = 1)).symm
    (often_recurrent w (fun x => x.2 j = 2)).symm

abbrev WatchState (Q : Type) (k d : ℕ) := Q × Recent (Symbol k d)
abbrev watchMax (k d : ℕ) := 2 * Fintype.card (Symbol k d) + 1

def watchPriority (m : Recent (Symbol k d)) (a : Symbol k d) : Fin (watchMax k d + 1) :=
  ⟨recColour envTest (window m a),by
    have := Finset.card_le_univ (window m a)
    unfold recColour watchMax
    split <;> omega⟩

def envAutomaton (A : TreeAut S Q O R k d) : TreeAut S (WatchState Q k d) O R 0 (watchMax k d) :=
  ⟨(A.start,fun _ => ∅),fun a x o r =>
    let e := A.next a x.1 o r
    (e.1,(e.2.1,remember x.2 e.2.2),watchPriority x.2 e.2.2,Fin.elim0)⟩

def Env (A : TreeAut S Q O R k d) (t : Tree S) :=
  ∃ s, Accept A t s ∧ ∀ r, balanced (fun i => (edge A t s (past r i) (r i)).2.2)

def FiniteCost (A : TreeAut S Q O R k d) (t : Tree S) := ∃ b, D A t b

theorem finite_env {A : TreeAut S Q O R k d} {t : Tree S} (h : FiniteCost A t) : Env A t := by
  obtain ⟨b,s,w,c⟩ := h
  refine ⟨s,w,fun r j => ?_⟩
  exact bounded_streett (z := fun i => total A t s (past r i) j)
    (fun _ => rfl) (fun i => c _ j)

theorem watch_location (A : TreeAut S Q O R k d) (t : Tree S) (s : Runner O R) (l : List R) :
    ((location (envAutomaton A) t s l).1,(location (envAutomaton A) t s l).2.1) = location A t s l := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    rw [location,location,← ih]
    rfl

theorem watch_iff (A : TreeAut S Q O R k d) (t : Tree S) :
    D (envAutomaton A) t 0 ↔ Env A t := by
  have path : ∀ s : Runner O R, ∀ r : ℕ → R,
      Wins (fun i => (edge (envAutomaton A) t s (past r i) (r i)).2.2.1.val) ↔
        Wins (fun i => (edge A t s (past r i) (r i)).2.2.1.val) ∧
        balanced (fun i => (edge A t s (past r i) (r i)).2.2) := by
    intro s r
    let w := fun i => (edge A t s (past r i) (r i)).2.2
    let m := fun i => (location (envAutomaton A) t s (past r i)).2.2
    have step : ∀ i, m (i+1) = remember (m i) (w i) := by
      intro i
      unfold m w edge
      rw [past,location,← watch_location A t s (past r i)]
      rfl
    have eq : (fun i => (edge (envAutomaton A) t s (past r i) (r i)).2.2.1.val) =
        (fun i => recColour envTest (window (m i) (w i))) := by
      funext i
      unfold m w edge
      rw [← watch_location A t s (past r i)]
      rfl
    rw [eq]
    exact (monitor_correct envTest step).trans (env_test_iff w)
  constructor
  · rintro ⟨s,a,_⟩
    exact ⟨s,fun r => ((path s r).mp (a r)).1,fun r => ((path s r).mp (a r)).2⟩
  · rintro ⟨s,a,b⟩
    exact ⟨s,fun r => (path s r).mpr ⟨a r,b r⟩,fun _ j => Fin.elim0 j⟩

end Parity
