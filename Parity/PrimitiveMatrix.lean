module
public import Parity.UniformTester
public import Mathlib.Computability.Halting

@[expose] public section
namespace Parity
set_option maxHeartbeats 2000000
open Nat.Partrec.Code Encodable

abbrev NatTest := ℕ × ℕ × ℕ → Bool

theorem bounded_result {f : NatTest} (h : Computable f) (b : Bool) :
    ∃ g : NatTest, Primrec g ∧ ∀ n u,
      (∃ v, g (n,u,v) = true) ↔ ∃ v, f (n,u,v) = b := by
  obtain ⟨c,e⟩ := exists_code.mp h
  have value (x : ℕ × ℕ × ℕ) : eval c (encode x) = Part.some (encode (f x)) := by
    rw [e]; simp only [encodek]; simp
  let input := fun z : ℕ × ℕ × ℕ => (z.1,z.2.1,z.2.2.unpair.1)
  let time := fun z : ℕ × ℕ × ℕ => z.2.2.unpair.2
  let g := fun z => decide (evaln (time z) c (encode (input z)) = some (encode b))
  have un : Primrec (fun z : ℕ × ℕ × ℕ => z.2.2.unpair) :=
    Primrec.unpair.comp (Primrec.snd.comp .snd)
  have a : Primrec input :=
    Primrec.fst.pair ((Primrec.fst.comp .snd).pair (Primrec.fst.comp un))
  have p : Primrec time := Primrec.snd.comp un
  have gp : Primrec g := (Primrec.eq.comp
    (primrec_evaln.comp ((p.pair (.const c)).pair (Primrec.encode.comp a))) (.const _)).decide
  refine ⟨g,gp,fun n u => ?_⟩
  constructor
  · rintro ⟨v,hv⟩
    have ev := evaln_sound (show encode b ∈ evaln (time (n,u,v)) c
      (encode (input (n,u,v))) from of_decide_eq_true hv)
    rw [value,Part.mem_some_iff] at ev
    exact ⟨_,(Encodable.encode_injective ev).symm⟩
  rintro ⟨v,hv⟩
  obtain ⟨t,ht⟩ := evaln_complete.mp (show encode b ∈ eval c (encode (n,u,v)) by
    rw [value,hv]; exact Part.mem_some _)
  exact ⟨Nat.pair v t,by simpa [g,time,input] using ht⟩

theorem event_tester {f : NatTest} (h : Computable f) :
    ∃ T : Tester, ∀ n,
      (∃ b, ∀ i, EventAt (indexedProgram T n true) i → i ≤ b) ↔
        ∃ u, ∀ v, f (n,u,v) = true := by
  obtain ⟨g,p,e⟩ := bounded_result h false
  obtain ⟨T,t⟩ := primitive_tester (p.cond (.const false) (.const true))
  refine ⟨T,fun n => (trial_finite (t n)).trans (exists_congr fun u => ?_)⟩
  have eq := not_congr (e n u)
  push Not at eq
  simpa using eq

theorem halt_tester {f : NatTest} (h : Computable f) :
    ∃ T : Tester, ∀ n,
      (∃ i, instruction (indexedProgram T n false) (computation (indexedProgram T n false) i) = none)
        ↔ ∃ v, f (n,0,v) = true := by
  obtain ⟨g,p,e⟩ := bounded_result h true
  obtain ⟨T,t⟩ := primitive_tester p
  exact ⟨T,fun n => (trial_halts (t n)).trans (e n 0)⟩

end Parity
