module
public import Parity.LegalTest

@[expose] public section
namespace Parity
open scoped Classical
variable {A B Q C : Type} {r m : ℕ} [Fintype Q] [Fintype C]

def Target (p : Q) (letter : A × B → Letter Q C r) (T : (ℕ → A × B) → Prop)
    (n : ℕ) (u : ℕ → A × B) := T u → AcceptFrom (letter ∘ u) n 0 p 0

noncomputable def pastBuffers (L : ClassList (Letter Q C r) m) (R : ℕ)
    (letter : A × B → Letter Q C r) (f : List A → A → B) :
    List A → Buffers (Letter Q C r)
  | [] => fun _ => []
  | a::l => tickQueue L R (pastBuffers L R letter f l) (letter (a,f l a))

noncomputable def rowPolicy (L : ClassList (Letter Q C r) m) (R : ℕ)
    (letter : A × B → Letter Q C r) (f : List A → A → B) (l : List A) (a : A) :
    ChoiceRow (Letter Q C r) m :=
  let z := pastBuffers L R letter f l
  let b := letter (a,f l a)
  (⟨_,(cascade_step L R z b).1⟩,fun i => (arrivals L R z b i.val).1)

theorem policy_record (L : ClassList (Letter Q C r) m) (R : ℕ)
    (letter : A × B → Letter Q C r) (f : List A → A → B) (a : ℕ → A) :
    let w := fun i => letter (a i,answer f a i)
    let v := answer (rowPolicy L R letter f) a
    depthAt v = finalStage L R w ∧ Records (queues L R w) (received L R w) v := by
  intro w v
  have h : ∀ i, pastBuffers L R letter f (past a i) = queues L R w i := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [past,pastBuffers,ih,queues]; rfl
  have e : depthAt v = finalStage L R w := by
    funext i
    simp only [depthAt,v,answer,rowPolicy,h,finalStage]
    rfl
  refine ⟨e,⟨e.symm ▸ actual_timeline L R w,?_⟩⟩
  intro i j
  simp only [v,answer,rowPolicy,h,received]
  rfl

theorem lift_policy [DecidableEq (Letter Q C r)] (L : ClassList (Letter Q C r) m)
    {p : Q} {letter : A × B → Letter Q C r} {T : (ℕ → A × B) → Prop} {n : ℕ}
    (positive : ∀ a x y l, (letter a).edge x y l → 0 < l.1.val)
    (win : Reactive (Target p letter T n)) :
    Reactive (SummaryGame L p letter T) := by
  obtain ⟨f,hf⟩ := win
  let R := Fintype.card Q * (n+1)^Fintype.card C + 3
  refine ⟨fun l a => (f l a,rowPolicy L R letter f l a),fun a => ?_⟩
  let u := fun i => (a i,answer f a i)
  let w := letter ∘ u
  let v := answer (rowPolicy L R letter f) a
  obtain ⟨e,h⟩ := policy_record L R letter f a
  have pass := guarded_forward (n := n) L R w (by unfold R; omega)
    (fun _ => positive _) (T u) (hf a)
  refine ⟨?_,(row_exact h).mpr ?_,?_,?_⟩
  · intro t j zero
    change (v t).2 j = w t
    rw [← h.2 t j,zero]
    rfl
  · rw [e]
    exact policy_legal L w (by unfold R; omega)
  · change StageFair (depthAt v) _ _
    rw [e]
    exact pass.1
  · intro guard
    change reportCut p _ (transmit _ _ _ v)
    rw [same_reports h]
    apply (cut_detected (D := depthAt v) (fun t => (v t).1.isLt) p _).mp
    rw [e]
    exact pass.2 guard

end Parity
