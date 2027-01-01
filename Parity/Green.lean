module
public import Parity.Cohorts

@[expose] public section
namespace Parity
open scoped Classical
variable {X : Type} [Fintype X]

theorem often_choice (P : X → ℕ → Prop) (p : Often (fun j => ∃ x, P x j)) :
    ∃ x, Often (P x) := by
  by_contra h
  obtain ⟨a,stop⟩ := uniform_time (fun x i => ¬ P x i)
    (fun x => no_often (fun u => h ⟨x,u⟩))
  obtain ⟨i,l,x,g⟩ := p a
  exact stop i l x g

inductive Span (R : ℕ → X → X → Prop) : ℕ → X → ℕ → X → Prop
  | done {i x} : Span R i x i x
  | more {i x y j z} : R i x y → Span R (i+1) y j z → Span R i x j z

theorem infinite_span (S : ℕ → X → Prop) (R : ℕ → X → X → Prop) (a : ℕ)
    (pred : ∀ i ≥ a, ∀ y, S (i+1) y → ∃ x, S i x ∧ R i x y)
    (far : Often (fun i => ∃ y, S i y)) :
    ∃ x : ℕ → X, ∀ i ≥ a, R i (x i) (x (i+1)) := by
  have back : ∀ j ≥ a, ∀ y, S j y → ∃ x, Span R a x j y := by
    intro j l
    induction j,l using Nat.le_induction with
    | base => exact fun y _ => ⟨y,.done⟩
    | succ j l ih =>
      intro y u
      obtain ⟨z,h,r⟩ := pred j l y u
      obtain ⟨x,s⟩ := ih z h
      have append : ∀ i v t w, Span R i v t w → ∀ b, R t w b → Span R i v (t+1) b := by
        intro i v t w s
        induction s with
        | done => exact fun _ edge => .more edge .done
        | more f _ ih => exact fun _ edge => .more f (ih _ edge)
      exact ⟨x,append _ _ _ _ s y r⟩
  let live := fun i x => Often (fun j => ∃ y, Span R i x j y)
  have init : ∃ x, live a x := by
    apply often_choice (fun x j => ∃ y, Span R a x j y)
    intro n
    obtain ⟨j,l,y,v⟩ := far (a+n)
    obtain ⟨x,r⟩ := back _ (by omega) y v
    exact ⟨j,by omega,x,y,r⟩
  have next : ∀ i x, live i x → ∃ y, R i x y ∧ live (i+1) y := by
    intro i x ok
    obtain ⟨y,p⟩ := often_choice (fun y j => R i x y ∧ ∃ z, Span R (i+1) y j z) (by
      intro n
      obtain ⟨j,l,z,path⟩ := ok (i+1+n)
      cases path with
      | done => omega
      | more e q => exact ⟨j,by omega,_,e,z,q⟩)
    exact ⟨y,(p 0).choose_spec.2.1,fun n => by
      obtain ⟨j,l,_,g⟩ := p n
      exact ⟨j,l,g⟩⟩
  obtain ⟨x,u⟩ := init
  let Y := fun i => {v // live (a+i) v}
  have succ : ∀ i (v : Y i), ∃ w : Y (i+1), R (a+i) v.val w.val := by
    intro i v
    obtain ⟨w,e,h⟩ := next _ _ v.property
    exact ⟨⟨w,h⟩,e⟩
  choose f step using succ
  let z := fun i => Nat.rec (motive := Y) ⟨x,u⟩ f i
  refine ⟨fun j => (z (j-a)).val,fun i l => ?_⟩
  have h := step (i-a) (z (i-a))
  change R (a+(i-a)) (z (i-a)).val (z (i-a+1)).val at h
  let v := fun j => (z j).val
  change R (a+(i-a)) (v (i-a)) (v (i-a+1)) at h
  rw [Nat.add_sub_of_le l,show i-a+1 = i+1-a by omega] at h
  exact h

def ContinuousFlow (w : ℕ → Flow X) :=
  (∀ i x, (w i).dst x ↔ (w (i+1)).src x) ∧
    ∀ i, ¬ (w i).cut → ∀ y, (w i).dst y → ∃ x, (w i).src x ∧ (w i).edge x y

def HasTail (w : ℕ → Flow X) :=
  ∃ (x : ℕ → X) (a : ℕ), (∀ i ≥ a, (w i).src (x i) ∧ (w i).edge (x i) (x (i+1))) ∧
    Often (fun i => (w i).hit (x (i+1)))

def Lasting (w : ℕ → Flow X) := ¬ Often (fun i => (w i).cut)
def Flashes (w : ℕ → Flow X) := Often (fun i => green (ages w i) (w i))

variable {w : ℕ → Flow X}

theorem green_tail (flow : ContinuousFlow w) (last : Lasting w) (lit : Flashes w) :
    HasTail w := by
  obtain ⟨a,ok⟩ := no_often last
  let R := fun i x y => (w i).src x ∧ (w i).edge x y ∧
    (assigned (ages w i) (w i) y → (w i).hit y ∨ (ages w i x).val < Fintype.card X)
  have pred : ∀ i ≥ a, ∀ y, (w (i+1)).src y → ∃ x, (w i).src x ∧ R i x y := by
    intro i l y h
    by_cases c : senior (ages w i) (w i) y < Fintype.card X
    · obtain ⟨x,s,e,k⟩ := senior_from c
      exact ⟨x,s,s,e,fun _ => Or.inr (k.trans_lt c)⟩
    · obtain ⟨x,s,e⟩ := flow.2 i (ok _ l) y ((flow.1 i y).mpr h)
      exact ⟨x,s,s,e,fun g => Or.inl (g.resolve_left c)⟩
  have far : Often (fun i => ∃ y, (w i).src y) := by
    intro j
    obtain ⟨i,l,g⟩ := lit j
    obtain ⟨x,m⟩ := g.1
    exact ⟨i+1,by omega,x,(flow.1 i x).mp m⟩
  obtain ⟨x,path⟩ := infinite_span (fun i => (w i).src) R a pred far
  refine ⟨x,a,fun i l => ⟨(path i l).1,(path i l).2.1⟩,?_⟩
  by_contra no
  obtain ⟨b,tail⟩ := no_often no
  obtain ⟨j,l,g⟩ := lit (a+b)
  have empty : ∀ i ≥ j+1, ¬ (ages w i (x i)).val < Fintype.card X := by
    intro i hi
    induction i,hi using Nat.le_induction with
    | base => exact fun t => (age_info (a := ages w j) (w := w j) t).1.2.1 g
    | succ i h ih =>
      intro t
      have k := (age_info (a := ages w i) (w := w i) t).1.2.2.2
      exact ih (((path i (by omega)).2.2 k).resolve_left (tail i (by omega)))
  obtain ⟨i,u,z⟩ := lit (j+1)
  have y := (flow.1 i _).mpr (path (i+1) (by omega)).1
  exact empty i u (((path i (by omega)).2.2 (z.2 _ y)).resolve_left (tail i (by omega)))

end Parity
