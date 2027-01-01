module
public import Parity.LiftPolicy

@[expose] public section
namespace Parity
open scoped Classical

variable {A B X Q C : Type} {r m : ℕ}
variable [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C]
  [DecidableEq (Letter Q C r)]

def BoundStrategy (p : Q) (letter : A × B → Letter Q C r) (T : (ℕ → A × B) → Prop) (m : ℕ) :=
  ∃ (Y : Type) (_ : Fintype Y) (z : Y) (step : Y → A → Y) (out : Y → A → B),
    ∀ a, Target p letter T (derivedBound Q C r (Fintype.card Y) m)
      (fun i => (a i,transmit z step out a i))

theorem project_graph (L : ClassList (Letter Q C r) m)
    {p : Q} {letter : A × B → Letter Q C r} {T : (ℕ → A × B) → Prop}
    {Y : Type} [Fintype Y] (z : Y) (step : Y → A → Y)
    (out : Y → A → B × ChoiceRow (Letter Q C r) m)
    (win' : ∀ a, SummaryGame L p letter T (fun i => (a i,transmit z step out a i))) :
    ∀ a, Target p letter T (derivedBound Q C r (Fintype.card Y) m)
      (fun i => (a i,(transmit z step out a i).1)) := by
  let graph := fun (x : Y) d y => ∃ a : A, step x a = y ∧ (out x a).2.1.val = d
  have fair : fairGraph graph z (stableNumber L) m := by
    intro x d init path
    choose a ha using path
    have eq : ∀ t, wordScan z step a t = x t := by
      intro t
      induction t with
      | zero => exact init.symm
      | succ t ih => rw [wordScan,ih,(ha t).1]
    have e : depthAt (fun i => (transmit z step out a i).2) = d := by
      funext i
      simp only [depthAt,transmit,eq,(ha i).2]
    rw [← e]
    exact (win' a).2.2.1
  intro a
  let x := wordScan z step a
  let u := fun i => (a i,(out (x i) (a i)).1)
  let v := fun i => (out (x i) (a i)).2
  let w := letter ∘ u
  obtain ⟨P,U,h,data⟩ := restore v w
  obtain ⟨start,legal,_,cut⟩ := win' a
  have entry : ∀ i, U i 0 = (w i,[w i]) := by
    intro i
    apply Prod.ext _ (data i)
    let j : Fin m := ⟨0,Nat.zero_lt_of_lt (v i).1.isLt⟩
    exact (h.2 i j).trans (start i j rfl)
  apply guarded_extraction (x := x) ((row_exact h).mp legal) entry fair
    (fun i => ⟨a i,rfl,rfl⟩) (T u)
  intro ht
  have good : reportCut p (stableNumber L) (transmit (fun _ => testsFor [])
      advanceDevice reportOf v) := cut ht
  rw [same_reports h] at good
  exact (cut_detected (D := depthAt v) (fun t => (v t).1.isLt) p _).mpr good

theorem project_policy (L : ClassList (Letter Q C r) m)
    {p : Q} {letter : A × B → Letter Q C r} {T : (ℕ → A × B) → Prop} (test : WordTest T)
    (win : Reactive (SummaryGame L p letter T)) : BoundStrategy p letter T m := by
  obtain ⟨Y,_,z,step,out,win'⟩ := (realizable (summary_test L p letter test)).mp win
  exact ⟨Y,inferInstance,z,step,fun x a => (out x a).1,project_graph L z step out win'⟩

omit [DecidableEq (Letter Q C r)] in
theorem bounded_policy {p : Q} {letter : A × B → Letter Q C r} {T : (ℕ → A × B) → Prop}
    (win : BoundStrategy p letter T m) : ∃ n, Reactive (Target p letter T n) := by
  obtain ⟨Y,_,z,step,out,h⟩ := win
  refine ⟨derivedBound Q C r (Fintype.card Y) m,fun l => out (storeInput z step l),fun a => ?_⟩
  simp only [answer,history_scan]
  exact h a

theorem conditional_game (L : ClassList (Letter Q C r) m)
    (p : Q) (letter : A × B → Letter Q C r) {T : (ℕ → A × B) → Prop} (test : WordTest T)
    (positive : ∀ a x y l, (letter a).edge x y l → 0 < l.1.val) :
    ((∃ n, Reactive (Target p letter T n)) ↔ Reactive (SummaryGame L p letter T)) ∧
    (Reactive (SummaryGame L p letter T) → BoundStrategy p letter T m) :=
  ⟨⟨fun ⟨_,h⟩ => lift_policy L positive h,fun h => bounded_policy (project_policy L test h)⟩,
    project_policy L test⟩

end Parity
