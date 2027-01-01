module
public import Parity.BlockLabels

@[expose] public section
namespace Parity
noncomputable section
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 65536

variable {k : ℕ} {B : Type} [Primcodable B] {Q : ℕ → Type}

structure ProgramLabels (P : ∀ n, Program (Q n) k) (B : Type) [Primcodable B] where
  chart : ∀ n, Book (Q n) B
  keys : Primrec (fun n => (chart n).keys)
  init : Primrec (fun n => (chart n).key (P n).start)
  signal : ∀ {I C : Type} [Primcodable C] {c : I → C} (n : I → ℕ),
    Via c n → ∀ (x : ∀ i, Q (n i)), Via c (fun i => (chart (n i)).key (x i)) →
      Via c (fun i => (P (n i)).event (x i))
  step : ∀ {I C : Type} [Primcodable C] {c : I → C} (n : I → ℕ),
    Via c n → ∀ (x : ∀ i, Q (n i)) (z : Flags k),
    Via c (fun i => (chart (n i)).key (x i)) →
    Via c (fun i => ((chart (n i)).prod (Book.const (OpRow k))).opt.key
      ((P (n i)).next (x i) z))

def trialLabels [Nonempty B] {G : ℕ → RegBlock k} (h : BlockLabels G B) (x y i : Fin k) (a : Bool) :
    ProgramLabels (fun n => trialProgram (testBlock (G n) i) x y a) (Option (Option B ⊕ Bool)) := by
  let b := fun n => (h.chart n).opt.sum (Book.const Bool)
  let K := fun n => (b n).opt
  let P := fun n => trialProgram (testBlock (G n) i) x y a
  refine ⟨K,prim_opt.comp (prim_sum.comp (prim_opt.comp h.keys) (.const _)),
    Primrec.option_some.comp (Primrec.sumInl.comp (Primrec.option_some.comp h.init)),?_,?_⟩
  · intro I C _ c n _ p hp
    apply (hp.map (Primrec.not.comp Primrec.option_isSome)).eqv
    intro j
    cases p j <;> rfl
  intro I C _ c n hn p z hp
  let out := fun t (q : Option (Option (G t).Ctrl ⊕ Bool)) =>
    ((K t).prod (Book.const (OpRow k))).opt.key ((P t).next q z)
  apply Via.optCases (fun j => b (n j)) p hp (fun j => out (n j))
  · by_cases e : z y = true
    · exact ((((hn.map h.init).someKey.inlKey Bool).someKey.both (.fix (shiftReg x 1))).someKey).eqv
        fun j => by simp only [out,P,trialProgram,trialControl,e,↓reduceIte]; rfl
    exact (Via.fix (some (none,shiftReg y 2) : Option (Option (Option B ⊕ Bool) × OpRow k))).eqv
      fun j => by simp only [out,P,trialProgram,trialControl,e]; rfl
  intro J r q hq
  apply Via.sumCases (fun j => (h.chart (n (r j))).opt) (fun _ => Book.const Bool) q hq
    (fun j u => out (n (r j)) (some u))
  · intro L s v hv
    apply Via.optCases (fun j => h.chart (n (r (s j)))) v hv
      (fun j u => out (n (r (s j))) (some (.inl u)))
    · exact Via.fix (some (some (Sum.inr (!z i) : Option B ⊕ Bool),guardRow z (shiftReg i 2)))
    intro M t w hw
    have run := h.run _ (hn.sub (r ∘ s ∘ t)) w z hw
    exact (((run.left.inlKey Bool).someKey).both (run.right.finite (guardRow z))).someKey
  intro L s v hv
  apply Via.fixedCases (f := v) hv (fun j u => out (n (r (s j))) (some (.inr u)))
  intro u
  have start := ((((hn.sub (r ∘ s)).map h.init).someKey.inlKey Bool).someKey.both
    (.fix (shiftReg y 1))).someKey
  cases a <;> cases u <;> first | exact start | exact Via.fix none |
    exact Via.fix (some (none,0))

theorem indexed_labels (T : Tester) (a : Bool) :
    ∃ (B : Type) (_ : Primcodable B) (_ : Nonempty B),
      Nonempty (ProgramLabels (fun n => indexedProgram T n a) B) := by
  let := T.block.finite
  let := Primcodable.ofEquiv _ (Fintype.equivFin T.block.Ctrl)
  let := (wipeBlock (testZ T)).finite
  let := Primcodable.ofEquiv _ (Fintype.equivFin (wipeBlock (testZ T)).Ctrl)
  let := (⟨T.block.entry⟩ : Nonempty T.block.Ctrl)
  let := (⟨(wipeBlock (testZ T)).entry⟩ : Nonempty (wipeBlock (testZ T)).Ctrl)
  let h := chainLabels (chainLabels (fillLabels T.k) (fixedLabels T.block))
    (fixedLabels (wipeBlock (testZ T)))
  exact ⟨_,_,⟨none⟩,⟨trialLabels h (testX T) (testY T) (testOut T) a⟩⟩

end
end Parity
