module
public import Parity.ParityLanguage
public import Parity.UniformCompression
public import Parity.Private

@[expose] public section
namespace Parity
variable {S Q O R I : Type} {k d n : ℕ} {A : TreeAut S Q O R k d} {i₀ : I}

def privateMove (A : TreeAut S Q O R k d) (n : ℕ) (a : Ann S Q O R I × Bool)
    (x y : Q × I × BVec k n) (p : Fin (d+1)) :=
  ∃ o, let r := lookup A a.1 x.1 x.2.1 o
       a.2 = r.1.1 ∧ y.1 = r.1.2.1 ∧ y.2.1 = r.2 ∧
         unpack y.2.2 = vector r.1.2.2.2 (unpack x.2.2) ∧ p = r.1.2.2.1

theorem private_path (A : TreeAut S Q O R k d) (i₀ : I) (n : ℕ)
    (α : ℕ → Ann S Q O R I) (δ : ℕ → Bool) :
    Success A i₀ n α δ ↔ ParityPath (A.start,i₀,pack n 0) (privateMove A n)
      (fun j => (α j,δ j)) := by
  constructor
  · rintro ⟨q,i,o,v,start,root,zero,step,even⟩
    let r := fun j => lookup A (α j) (q j) (i j) (o j)
    have bound : ∀ j a, v j a ≤ n := fun j => (step j).2.2.2.2
    refine ⟨fun j => (q j,i j,pack n (v j)),fun j => (r j).1.2.2.1,
      by simp [start,root,zero],fun j => ?_,even⟩
    obtain ⟨a,b,c,f,_⟩ := step j
    exact ⟨o j,a,b,c,by rw [unpack_pack (bound _),unpack_pack (bound _)]; exact f,rfl⟩
  · rintro ⟨x,p,init,step,even⟩
    choose o good using step
    refine ⟨fun j => (x j).1,fun j => (x j).2.1,o,fun j => unpack (x j).2.2,
      congrArg Prod.fst init,congrArg (fun y => y.2.1) init,?_,?_,?_⟩
    · dsimp only; rw [init]; exact unpack_pack (fun _ => Nat.zero_le n)
    · intro j
      obtain ⟨a,b,c,f,_⟩ := good j
      exact ⟨a,b,c,f,fun i => Nat.le_of_lt_succ ((x j).2.2 i).isLt⟩
    · apply (wins_congr (p := fun j => (p j).val) 0 _).mp even
      intro j _
      exact congrArg Fin.val (good j).2.2.2.2

variable [Fintype Q] [Fintype I]

theorem observer_exists (A : TreeAut S Q O R k d) (i₀ : I) (n : ℕ) :
    FixedMonitor A i₀ n := by
  obtain ⟨X,fin,e,G,h⟩ := test_parity
    (parity_test (A.start,i₀,pack n 0) (privateMove A n))
  exact ⟨X,fin,e,G,fun B δ x init step =>
    (private_path A i₀ n (letters B δ) δ).trans (h _ _ x init step)⟩

theorem inspector_lower (i₀ : I) (h : Universal A n) : J A i₀ n :=
  announcement_lower (observer_exists A i₀ n) h

-- Proposition 7. The public strategy sees announcements. The existential
-- private path is selected separately on each completed outcome.
theorem announcement_bounds [Nonempty R] (A : TreeAut S Q O R k d)
    (j : Fin (slotCount Q k d)) (n : ℕ) :
    (Universal A n → J A j n) ∧ (J A j n → Universal A (H k (serialWidth Q k) d n)) :=
  ⟨inspector_lower j,uniform_upper⟩

theorem uniform_word_reduction [Nonempty R] (A : TreeAut S Q O R k d) :
    (∃ b, Universal A b) ↔
    ∃ n, ∃ σ : Inspector S Q O R (Fin (slotCount Q k d)), ∀ B δ, follows B σ δ →
      AcceptFrom (privateWord A (letters B δ) δ) n 0 (A.start,rootSlot A) 0 := by
  rw [monitored_uniform A (observer_exists A _)]
  exact exists_congr fun n => exists_congr fun σ => forall_congr' fun B =>
    forall_congr' fun δ => imp_congr_right fun _ => private_correct

end Parity
