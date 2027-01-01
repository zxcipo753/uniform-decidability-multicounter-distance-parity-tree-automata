module
public import Parity.HardFamilies
public import Mathlib.Computability.Reduce

@[expose] public section
namespace Parity
set_option maxHeartbeats 2200000
open Nat.Partrec.Code Encodable Denumerable

def SigmaOneSet (A : ℕ → Prop) :=
  ∃ f : ℕ × ℕ → Bool, Computable f ∧ ∀ n, A n ↔ ∃ v, f (n,v) = true

def SigmaTwoSet (A : ℕ → Prop) :=
  ∃ f : NatTest, Computable f ∧ ∀ n, A n ↔ ∃ u, ∀ v, f (n,u,v) = true

def completeOne (A : ℕ → Prop) := SigmaOneSet A ∧ ∀ P, SigmaOneSet P → P ≤₀ A
def completeTwo (A : ℕ → Prop) := SigmaTwoSet A ∧ ∀ P, SigmaTwoSet P → P ≤₀ A

def machineIndex (c : Nat.Partrec.Code) (n : ℕ) := Nat.pair (encode c) n

theorem index_computable (c : Nat.Partrec.Code) : Computable (machineIndex c) :=
  (Primrec.encode.comp ((Primrec.const (encode c)).pair (Primrec.id (α := ℕ)))).to_comp

def findSuccess (x : ℕ × ℕ) := decide
  (evaln x.2.unpair.2 (ofNat Nat.Partrec.Code x.1.unpair.1)
    (encode (x.1.unpair.2,x.2.unpair.1)) = some (encode true))

def avoidFailure (x : ℕ × ℕ × ℕ) := decide
  (evaln x.2.2.unpair.2 (ofNat Nat.Partrec.Code x.1.unpair.1)
    (encode (x.1.unpair.2,x.2.1,x.2.2.unpair.1)) ≠ some (encode false))

theorem find_computable : Computable findSuccess := by
  have fst : Primrec (fun x : ℕ × ℕ => x.1.unpair) := Primrec.unpair.comp .fst
  have snd : Primrec (fun x : ℕ × ℕ => x.2.unpair) := Primrec.unpair.comp .snd
  exact ((Primrec.eq.comp (primrec_evaln.comp
    (((Primrec.snd.comp snd).pair ((Primrec.ofNat _).comp (Primrec.fst.comp fst))).pair
      (Primrec.encode.comp ((Primrec.snd.comp fst).pair (Primrec.fst.comp snd))))) (.const _)).decide).to_comp

theorem avoid_computable : Computable avoidFailure := by
  have fst : Primrec (fun x : ℕ × ℕ × ℕ => x.1.unpair) := Primrec.unpair.comp .fst
  have snd : Primrec (fun x : ℕ × ℕ × ℕ => x.2.2.unpair) := Primrec.unpair.comp (Primrec.snd.comp .snd)
  have arg := (Primrec.snd.comp fst).pair ((Primrec.fst.comp .snd).pair (Primrec.fst.comp snd))
  exact ((Primrec.eq.comp (primrec_evaln.comp
    (((Primrec.snd.comp snd).pair ((Primrec.ofNat _).comp (Primrec.fst.comp fst))).pair
      (Primrec.encode.comp arg))) (.const _)).not.decide).to_comp

theorem search_projection {A : ℕ → Prop} (h : ∀ n, A n ↔ ∃ v, findSuccess (n,v) = true) :
    completeOne A := by
  refine ⟨⟨findSuccess,find_computable,h⟩,?_⟩
  rintro P ⟨f,p,e⟩
  obtain ⟨c,ec⟩ := exists_code.mp p
  have value (x : ℕ × ℕ) : eval c (encode x) = Part.some (encode (f x)) := by
    rw [ec]; simp only [encodek]; simp
  refine ⟨machineIndex c,index_computable c,fun n => ?_⟩
  rw [e,h]
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨j,hj⟩ := evaln_complete.mp (show encode true ∈ eval c (encode (n,v)) by
      rw [value,hv]; exact Part.mem_some _)
    exact ⟨Nat.pair v j,by simpa [findSuccess,machineIndex] using hj⟩
  rintro ⟨w,hw⟩
  have m : encode true ∈ evaln w.unpair.2 c (encode (n,w.unpair.1)) := by
    simpa [findSuccess,machineIndex] using hw
  have ev := evaln_sound m
  rw [value,Part.mem_some_iff] at ev
  exact ⟨_,(Encodable.encode_injective ev).symm⟩

theorem event_projection {A : ℕ → Prop} (h : ∀ n, A n ↔ ∃ u, ∀ v, avoidFailure (n,u,v) = true) :
    completeTwo A := by
  refine ⟨⟨avoidFailure,avoid_computable,h⟩,?_⟩
  rintro P ⟨f,p,e⟩
  obtain ⟨c,ec⟩ := exists_code.mp p
  have value (x : ℕ × ℕ × ℕ) : eval c (encode x) = Part.some (encode (f x)) := by
    rw [ec]; simp only [encodek]; simp
  refine ⟨machineIndex c,index_computable c,fun n => ?_⟩
  rw [e,h]
  refine exists_congr fun u => ?_
  constructor
  · intro all w
    apply decide_eq_true
    intro m
    have hw : encode false ∈ evaln w.unpair.2 c (encode (n,u,w.unpair.1)) := by
      simpa [machineIndex] using m
    have ev := evaln_sound hw
    rw [value,all,Part.mem_some_iff] at ev
    exact Bool.false_ne_true (Encodable.encode_injective ev)
  intro all v
  cases hv : f (n,u,v) with
  | true => rfl
  | false =>
    obtain ⟨j,hj⟩ := evaln_complete.mp (show encode false ∈ eval c (encode (n,u,v)) by
      rw [value,hv]; exact Part.mem_some _)
    have w := all (Nat.pair v j)
    simp [avoidFailure,machineIndex] at w
    exact (w hj).elim

end Parity
