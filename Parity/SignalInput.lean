module
public import Parity.SignalGuard

@[expose] public section
namespace Parity
set_option synthInstance.maxSize 8192
variable {M N : Type}

def finiteSets (e : M ≃ N) : Finset M ≃ Finset N where
  toFun := Finset.map e.toEmbedding
  invFun := Finset.map e.symm.toEmbedding
  left_inv := by intro s; ext x; simp
  right_inv := by intro s; ext x; simp

def deviceEquiv (m : ℕ) (e : M ≃ N) : Device M m ≃ Device N m :=
  let p := Equiv.prodCongr e (Equiv.refl Bool)
  let t := finiteSets p
  let v := Equiv.prodCongr (Equiv.prodCongr (Equiv.prodCongr (Equiv.prodCongr p t) t) t) t
  let u := Equiv.arrowCongr (Equiv.prodCongr e (Equiv.prodCongr e e)) v
  Equiv.arrowCongr (Equiv.refl (Fin m)) (Equiv.prodCongr e (Equiv.prodCongr (Equiv.refl Bool) u))

abbrev InputState (Q C : Type) (r m : ℕ) := Device (BitLetter Q C r) m × (Fin m → Bool)
abbrev PublicSymbol (Q C : Type) (r m : ℕ) :=
  Signal (GroupState (BitLetter Q C r)) (Fin m) (Fin m × Q)

variable {A B Q C : Type} {r m : ℕ} [DecidableEq (Letter Q C r)]

noncomputable def initialDevice (Q C : Type) (r m : ℕ) [DecidableEq (Letter Q C r)] :
    InputState Q C r m :=
  (deviceEquiv m (asBinary Q C r) (fun _ => testsFor []),fun _ => false)

noncomputable def feed (s : InputState Q C r m) (v : Augment A B (Letter Q C r) m) :
    InputState Q C r m :=
  let e := deviceEquiv m (asBinary Q C r)
  (e (advanceDevice (e.symm s.1) v.2.2),fun j => decide (v.2.2.1 = j))

open scoped Classical in
noncomputable def signals (L : ClassList (Letter Q C r) m) (p : Q)
    (letter : A × B → Letter Q C r) (s : InputState Q C r m) (v : Augment A B (Letter Q C r) m) :
    (A × B) × PublicSymbol Q C r m :=
  let z := (deviceEquiv m (asBinary Q C r)).symm s.1
  let a := v.2.2
  (original v,decide ((∀ j : Fin m, j.val = 0 → a.2 j = letter (original v)) ∧ rowLegal L z a),
    fun j => (decide (j.val ≤ a.1.val),decide (stableNumber L j.val ∨ j.val < a.1.val)),
    fun k => groupCode p k.2 (stableNumber L k.1.val) (asFactor k.1 (s.2 k.1) (reportOf z a)))

theorem signal_state (v : ℕ → Augment A B (Letter Q C r) m) (i : ℕ) :
    let s := wordScan (initialDevice Q C r m) feed v i
    let w := fun j => (v j).2.2
    let rep := transmit (fun _ => testsFor []) advanceDevice reportOf w
    (deviceEquiv m (asBinary Q C r)).symm s.1 = deviceAt w i ∧
    ∀ j, s.2 j = wordScan false (fun _ a => decide (a.1 = j)) rep i := by
  induction i with
  | zero =>
    simp only [wordScan,initialDevice,Equiv.symm_apply_apply]
    exact ⟨rfl,fun _ => trivial⟩
  | succ i ih =>
    dsimp only
    rw [wordScan]
    constructor
    · simp only [feed,Equiv.symm_apply_apply,ih.1]; rfl
    · intro j
      rw [wordScan]; rfl

theorem signal_fair (D : ℕ → ℕ) (stable : ℕ → Prop) (m : ℕ) :
    (∀ j : Fin m, Often (fun i => j.val ≤ D i) →
      Often (fun i => stable j.val ∨ j.val < D i)) ↔ StageFair D stable m := by
  constructor
  · intro h j jm ns hit i
    obtain ⟨b,l,t⟩ := h ⟨j,jm⟩ hit i
    exact ⟨b,l,t.resolve_left ns⟩
  · intro h j hit i
    by_cases st : stable j.val
    · exact ⟨i,le_rfl,Or.inl st⟩
    obtain ⟨b,l,t⟩ := h _ j.isLt st hit i
    exact ⟨b,l,Or.inr t⟩

variable [Fintype Q] [DecidableEq Q] [Fintype C] [DecidableEq C]

def readSignals (Q C : Type) [Fintype Q] [DecidableEq Q] [Fintype C] [DecidableEq C]
    (r m : ℕ) (G : Machine (A × B)) : Machine ((A × B) × PublicSymbol Q C r m) :=
  guardedSignal (X := GroupState (BitLetter Q C r)) (none,false) (Fin m) (Fin m × Q) G

instance deviceDecide [DecidableEq M] [Fintype M] : DecidableEq (Device M m) := by
  unfold Device Snapshot TestState JoinState PartState
  infer_instance

instance inputFinite : Fintype (InputState Q C r m) := by
  unfold InputState Device Snapshot TestState JoinState PartState BitLetter
  infer_instance

noncomputable def summaryMachine (L : ClassList (Letter Q C r) m) (p : Q)
    (letter : A × B → Letter Q C r) (G : Machine (A × B)) :=
  preMachine (initialDevice Q C r m) feed (signals L p letter) (readSignals Q C r m G)

theorem exact_machine (L : ClassList (Letter Q C r) m) (p : Q)
    (letter : A × B → Letter Q C r) (G : Machine (A × B)) (v : ℕ → Augment A B (Letter Q C r) m) :
    reads (summaryMachine L p letter G) v ↔ SummaryGame L p letter (reads G) v := by
  let w := fun i => (v i).2.2
  let rep := transmit (fun _ => testsFor []) advanceDevice reportOf w
  let b := transmit (initialDevice Q C r m) feed (signals L p letter) v
  have eq : ∀ k : Fin m × Q, (fun i => (b i).2.2.2 k) =
      groupCode p k.2 (stableNumber L k.1.val) ∘ factorWord k.1 rep := by
    intro k
    funext i
    simp only [b,transmit,signals,(signal_state v i).1,(signal_state v i).2]
    rfl
  rw [summaryMachine,reads_pre,readSignals,guard_signal]
  have cuts : (∃ k, reads (buchiMachine (none,false)) (fun i => (b i).2.2.2 k)) ↔
      reportCut p (stableNumber L) rep := by
    simp only [eq,reportCut,Prod.exists]
    exact exists_congr fun j => (exists_congr fun q => group_code p q (stableNumber L j.val)
      (factorWord j rep)).trans exists_and_left
  change _ ∧ (∀ i, (b i).2.1 = true) ∧ (reads G (original ∘ v) → _) ↔ _
  rw [cuts]
  have legal : (∀ i, (b i).2.1 = true) ↔
      (∀ i (j : Fin m), j.val = 0 → (w i).2 j = letter (original (v i))) ∧ validRows L w := by
    simp only [b,transmit,signals,decide_eq_true_eq,validRows,w,forall_and]
    exact and_congr Iff.rfl (forall_congr' fun i => by rw [(signal_state v i).1])
  rw [legal]
  have fair := signal_fair (depthAt w) (stableNumber L) m
  simp only [transmit,signals,decide_eq_true_eq] at *
  exact ⟨fun ⟨f,⟨a,h⟩,c⟩ => ⟨a,h,fair.mp f,c⟩,fun ⟨a,h,f,c⟩ => ⟨fair.mpr f,⟨a,h⟩,c⟩⟩

end Parity
