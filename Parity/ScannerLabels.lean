module
public import Parity.ProgramLabels
@[expose] public section
namespace Parity
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 65536

variable {k d : ℕ} {S R B D X : Type} {Q O : ℕ → Type}

def rowLabel (b : Book X B) (e : Bool × X × Fin (d+1) × List (Command k)) :=
  (e.1,b.key e.2.1,e.2.2.1.val,e.2.2.2.map letterOf)

structure MixedLabels (A : ∀ n, Mixed S (Q n) (O n) R k d) (B D : Type)
    [Primcodable B] [Primcodable D] where
  states : ∀ n, Book (Q n) B
  offers : ∀ n, Book (O n) D
  stateKeys : Primrec (fun n => (states n).keys)
  offerKeys : Primrec (fun n => (offers n).keys)
  init : Primrec (fun n => (states n).key (A n).start)
  signs : Primrec (fun n => (A n).upper)
  step : ∀ {I C : Type} [Primcodable C] {c : I → C} (n : I → ℕ),
    Via c n → ∀ (x : ∀ i, Q (n i)) (o : ∀ i, O (n i)) (s : S) (r : R),
    Via c (fun i => (states (n i)).key (x i)) →
    Via c (fun i => (offers (n i)).key (o i)) →
    Via c (fun i => rowLabel (states (n i)) ((A (n i)).next s (x i) (o i) r))

def phaseBook (b : Book X B) (k : ℕ) :=
  ((b.prod (Book.const (Lens k))).sum (Book.const (Bool ⊕ Bool))).opt

def scanLabel (b : Book X B) (e : Phase X k × List (Command 2)) :=
  ((phaseBook b k).key e.1,e.2.map letterOf)

variable [Primcodable B] [Nonempty B] {P : ∀ n, Program (Q n) k}
  {I C : Type} [Primcodable C] {c : I → C} {n : I → ℕ}

theorem advance_labels (h : ProgramLabels P B) (hn : Via c n)
    (q : ∀ i, Q (n i)) (hq : Via c (fun i => (h.chart (n i)).key (q i)))
    (a : Bool) (l : Lens k) (z : Flags k) :
    Via c (fun i => scanLabel (h.chart (n i)) (advanceScan (P (n i)) a (q i) l z)) := by
  let b := fun i => (h.chart (n i)).prod (Book.const (OpRow k))
  let f := fun i (u : Option (Q (n i) × OpRow k)) =>
    scanLabel (h.chart (n i)) (k := k) (match u with
    | none => (resultOf (if l.isSome then a else !a),[])
    | some (r,y) => (scanning r l,counted l y))
  refine Via.eqv (f := fun i => f i ((P (n i)).next (q i) z)) ?_ (fun i => by
    unfold advanceScan; cases (P (n i)).next (q i) z <;> rfl)
  apply Via.optCases b (fun i => (P (n i)).next (q i) z) (h.step n hn q z hq) f
  · exact Via.fix (some (Sum.inr (Sum.inr (if l.isSome then a else !a)) :
        (B × Lens k) ⊕ (Bool ⊕ Bool)),([] : List (LetterOp 2)))
  intro J r w hw
  exact ((hw.left.both (.fix l)).inlKey (Bool ⊕ Bool)).someKey.both
    (hw.right.finite fun y => (counted l y).map letterOf)

theorem scan_labels (h : ProgramLabels P B) (hn : Via c n)
    (p : ∀ i, Phase (Q (n i)) k)
    (hp : Via c (fun i => (phaseBook (h.chart (n i)) k).key (p i)))
    (a tag : Bool) (x : Option (Flags k)) (sel : Pick k) (delay : Bool) :
    Via c (fun i => scanLabel (h.chart (n i)) (scanMove (P (n i)) a tag x sel delay (p i))) := by
  let U := fun i => (h.chart (n i)).prod (Book.const (Lens k))
  let V := Book.const (Bool ⊕ Bool)
  let F := fun i w => scanLabel (h.chart (n i)) (scanMove (P (n i)) a tag x sel delay w)
  apply Via.optCases (fun i => (U i).sum V) p hp F
  · simp only [F,scanMove]
    split
    · exact Via.fix (some (Sum.inr (Sum.inr false) : (B × Lens k) ⊕ (Bool ⊕ Bool)),[])
    exact (((hn.map h.init).both (.fix sel.1)).inlKey (Bool ⊕ Bool)).someKey.both (.fix [])
  intro J r y hy
  apply Via.sumCases (fun j => U (r j)) (fun _ => V) y hy (fun j v => F (r j) (some v))
  · intro L s w hw
    let m := n ∘ r ∘ s
    have hm := hn.sub (r ∘ s)
    apply Via.fixedCases (f := fun j => (w j).2) hw.right
      (fun j l => F (r (s j)) (scanning (w j).1 l))
    intro l
    cases x with
    | none =>
      cases l with
      | none =>
        have e := h.signal m hm (fun j => (w j).1) hw.left
        exact (e.finite fun u => some (Sum.inr (Sum.inr (!a || u)) :
          (B × Lens k) ⊕ (Bool ⊕ Bool))).both (.fix [Sum.inr (0 : Fin 2)])
      | some _ =>
        exact Via.fix (some (Sum.inr (Sum.inr a) : (B × Lens k) ⊕ (Bool ⊕ Bool)),[])
    | some z =>
      simp only [F,scanning,scanMove]
      split
      · exact Via.fix (some (Sum.inr (Sum.inl ((l.map Prod.snd).getD false)) :
          (B × Lens k) ⊕ (Bool ⊕ Bool)),[])
      exact advance_labels h hm (fun j => (w j).1) hw.left a l z
  intro L s w hw
  apply Via.fixedCases (f := w) hw (fun j v => F (r (s j)) (some (.inr v)))
  rintro (d|d)
  · cases delay
    · exact Via.fix (some (Sum.inr (Sum.inr true) : (B × Lens k) ⊕ (Bool ⊕ Bool)),
        (testNow d).map letterOf)
    exact Via.fix (some (Sum.inr (Sum.inl d) : (B × Lens k) ⊕ (Bool ⊕ Bool)),bothUp.map letterOf)
  exact Via.fix (some (Sum.inr (Sum.inr d) : (B × Lens k) ⊕ (Bool ⊕ Bool)),[])

def oneLabels (h : ProgramLabels P B) (a tag : Bool) :
    MixedLabels (fun n => oneTree (P n) a tag) (Phase B k) (Pick k × Bool) := by
  refine ⟨fun i => phaseBook (h.chart i) k,fun _ => Book.const _,
    prim_opt.comp (prim_sum.comp (prim_cart.comp h.keys (.const _)) (.const _)),
    .const _,.const none,.const pairTest,?_⟩
  intro J D _ z m hm p o x r hp ho
  apply Via.fixedCases (f := o) ho (fun j u =>
    rowLabel (phaseBook (h.chart (m j)) k) ((oneTree (P (m j)) a tag).next x (p j) u r))
  intro u
  have col : Via z (fun j => (scanColor a (p j)).val) := by
    have co := hp.map (Primrec.option_map₁
      (Primrec.sumCasesOn (α := (B × Lens k) ⊕ (Bool ⊕ Bool)) (β := B × Lens k)
        (γ := Bool ⊕ Bool) (σ := (Unit × Lens k) ⊕ (Bool ⊕ Bool))
        (g := fun _ y => .inl ((),y.2)) (h := fun _ y => .inr y) .id
        (Primrec.sumInl.comp ((Primrec.const ()).pair (Primrec.snd.comp .snd)))
        (Primrec.sumInr.comp .snd)))
    exact (co.finite fun y => (scanColor a (Q := Unit) (k := k) y).val).eqv fun j => by
      rcases p j with _|⟨⟨q,_|l⟩|(_|(_|_))⟩ <;> rfl
  simp only [oneTree,stated,scanner]
  cases respond a u.1 r with
  | none => exact (Via.fix true).both ((Via.fix (resultOf (Q := B) (k := k) true)).both
      (col.both (.fix [])))
  | some sel =>
    have y := scan_labels h hm p hp a tag x sel u.2
    exact (Via.fix false).both (y.left.both (col.both y.right))

end
end Parity
