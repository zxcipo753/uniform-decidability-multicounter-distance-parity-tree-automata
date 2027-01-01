module
public import Parity.ArcLabels
@[expose] public section
namespace Parity
open scoped Classical
noncomputable section
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 65536

variable {k : ℕ} {B X : Type}
abbrev NodeCode (X : Type) (k : ℕ) :=
  TransferNode (regDivisor k) (Option X) (ProgramToken X k) (Residue k)
abbrev OutCode (X : Type) (k : ℕ) := Option (NodeCode X k) × List (LetterOp 4)

def waitBook (b : Book X B) (k : ℕ) := b.opt.prod (tokenBook b k).opt
def pushBook (b : Book X B) (k : ℕ) :=
  b.opt.prod ((tokenBook b k).prod (Book.const (Residue k)))
def nodeBook (b : Book X B) (k : ℕ) :=
  (Book.const (Bool × Residue k)).sum
    (b.opt.sum ((waitBook b k).sum ((pushBook b k).sum (Book.const Unit))))

def pushCode (p : Option B) (t : ProgramToken B k) (y : Residue k) : Option (NodeCode B k) :=
  some (pushNode p t y)
def waitCode (p : Option B) (t : Option (ProgramToken B k)) : Option (NodeCode B k) :=
  some (waitNode p t)
def entryCode (k : ℕ) (p : Option B) : Option (NodeCode B k) := some (entryNode p)
def deadCode (B : Type) (k : ℕ) : OutCode B k := (some deadNode,[])

variable [Primcodable B]

theorem push_prim (B : Type) [Primcodable B] (k : ℕ) :
    Primrec (fun x : Option B × ProgramToken B k × Residue k => pushCode x.1 x.2.1 x.2.2) :=
  Primrec.option_some.comp (Primrec.sumInr.comp
    (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInl.comp .id))))

theorem wait_prim (B : Type) [Primcodable B] (k : ℕ) :
    Primrec₂ (waitCode (B := B) (k := k)) :=
  Primrec.option_some.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInl.comp .id)))

theorem entry_prim (B : Type) [Primcodable B] (k : ℕ) : Primrec (entryCode (B := B) k) :=
  Primrec.option_some.comp (Primrec.sumInr.comp (Primrec.sumInl.comp .id))

variable {I C : Type} [Primcodable C] {c : I → C} {n : I → ℕ}
    {Q : ℕ → Type} [∀ m, DecidableEq (Q m)] {P : ∀ m, Program (Q m) k}
    [Nonempty B] [NeZero k]

def transferOut (h : ProgramLabels P B) (i : ℕ) (a : Bool)
    (o : Token (ProgramToken (Q i) k)) (p : NodeCode (Q i) k) : OutCode B k :=
  let e := (transferMachine (controlGraph (P i)) (divisor_positive k)
    (fun x => decide (unrelated k x))).move a p o
  ((nodeBook (h.chart i) k).opt.key e.1,e.2.map letterOf)

omit [NeZero k] in
theorem push_labels (h : ProgramLabels P B) (hn : Via c n) (a d : Bool)
    (t : ∀ i, Option (ProgramToken (Q (n i)) k))
    (p : ∀ i, Option (Q (n i)) × ProgramToken (Q (n i)) k × Residue k)
    (hp : Via c (fun i => (pushBook (h.chart (n i)) k).key (p i))) :
    Via c (fun i => transferOut h (n i) a (d,t i) (pushNode (p i).1 (p i).2.1 (p i).2.2)) := by
  have v := hp.right.left.map (token_prim k B)
  have m := (clear_labels h hn (fun j => (p j).1) hp.left).both v.right
  have u := m.both hp.right.right
  let F := fun i (w : (Bool × OpTag k) × Residue k) =>
    let M := selectOp w.1
    let b := h.chart (n i)
    let y := (tokenBook b k).key (p i).2.1
    if d then (pushCode (b.opt.key (p i).1) y (M.step w.2).1,
      (upC ++ outputList (M.step w.2).2).map letterOf)
    else match M.last w.2 with
      | none => deadCode B k
      | some c => (entryCode k (tokenData y).1,(outputList c ++ closeC).map letterOf)
  refine Via.eqv (f := fun i => F i ((mayClear (P (n i)) (p i).1,
    (tokenData ((tokenBook (h.chart (n i)) k).key (p i).2.1)).2),(p i).2.2)) ?_ ?_
  · apply Via.fixedCases u F
    rintro ⟨u,y⟩
    dsimp only [F]
    split
    · exact ((hp.left.both (hp.right.left.both (.fix _))).map (push_prim B k)).both (.fix _)
    cases (selectOp u).last y with
    | none => exact Via.fix (deadCode B k)
    | some j => exact (v.left.map (entry_prim B k)).both (.fix _)
  intro i
  obtain ⟨me,te⟩ := arc_op (P (n i)) (p i).1 (h.chart (n i)) (p i).2.1
  simp only [F,transferOut,transferMachine,pushNode,me,← te]
  split
  · rfl
  split <;> rename_i eq <;> rw [eq] <;> rfl

omit [NeZero k] in
theorem wait_labels (h : ProgramLabels P B) (hn : Via c n) (a d : Bool)
    (t : ∀ i, Option (ProgramToken (Q (n i)) k))
    (p : ∀ i, Option (Q (n i)) × Option (ProgramToken (Q (n i)) k))
    (hp : Via c (fun i => (waitBook (h.chart (n i)) k).key (p i))) :
    Via c (fun i => transferOut h (n i) a (d,t i) (waitNode (p i).1 (p i).2)) := by
  cases d
  · apply Via.optCases (fun i => tokenBook (h.chart (n i)) k) (fun i => (p i).2) hp.right
      (fun i x => transferOut h (n i) a (false,t i) (waitNode (p i).1 x))
    · exact Via.fix ((none : Option (NodeCode B k)),terminalList.map letterOf)
    intro J r x hx
    have op := (clear_labels h (hn.sub r) (fun j => (p (r j)).1) (hp.left.sub r)).both
      (hx.map (token_prim k B)).right
    have node := ((hp.left.sub r).both (hx.both (op.finite fun y => (selectOp y).start))).map
      (push_prim B k)
    refine (node.both (.fix (closeA.map letterOf))).eqv fun j => ?_
    have e := (arc_op (P (n (r j))) (p (r j)).1 (h.chart (n (r j))) (x j)).1
    simp only [transferOut,transferMachine,waitNode,e,Bool.false_eq_true,↓reduceIte]
    rfl
  exact (hp.left.op hp.right (wait_prim B k)).both (.fix ((upA ++ upC).map letterOf))


theorem transfer_labels (h : ProgramLabels P B) (hn : Via c n) (a d : Bool)
    (t : ∀ i, Option (ProgramToken (Q (n i)) k))
    (ht : Via c (fun i => (tokenBook (h.chart (n i)) k).opt.key (t i)))
    (p : ∀ i, NodeCode (Q (n i)) k)
    (hp : Via c (fun i => (nodeBook (h.chart (n i)) k).key (p i))) :
    Via c (fun i => transferOut h (n i) a (d,t i) (p i)) := by
  let := (⟨⟨0,divisor_positive k⟩⟩ : Nonempty (Residue k))
  let F := fun i => transferOut h (n i) a (d,t i)
  let b := fun i => h.chart (n i)
  let Y := fun i => (pushBook (b i) k).sum (Book.const Unit)
  let W := fun i => (waitBook (b i) k).sum (Y i)
  apply Via.sumCases (fun _ => Book.const (Bool × Residue k))
    (fun i => (b i).opt.sum (W i)) p hp F
  · intro J r x hx
    apply Via.fixedCases (f := x) hx (fun j u => F (r j) (.inl u))
    rintro ⟨seen,w⟩
    cases a
    · exact Via.fix (some (scanNode true ⟨(w.val+1)%regDivisor k,
        Nat.mod_lt _ (divisor_positive k)⟩ : NodeCode B k),upA.map letterOf)
    simp only [F,transferOut,transferMachine,↓reduceIte]
    split
    · exact (((hn.sub r).map h.init).someKey.map (entry_prim B k)).both (.fix ([] : List (LetterOp 4)))
    exact Via.fix (deadCode B k)
  intro J r x hx
  apply Via.sumCases (fun j => (b (r j)).opt) (fun j => W (r j)) x hx
    (fun j y => F (r j) (.inr y))
  · intro L s q hq
    have test := permit_labels h (hn.sub (r ∘ s)) q hq _ (ht.sub (r ∘ s))
    refine (test.choose ((hq.op (ht.sub (r ∘ s)) (wait_prim B k)).both (.fix []))
      (.fix (deadCode B k))).eqv fun l => ?_
    simp only [F,transferOut,transferMachine,Function.comp_apply]
    split <;> rfl
  intro L s y hy
  apply Via.sumCases (fun j => waitBook (b (r (s j))) k) (fun j => Y (r (s j))) y hy
    (fun j v => F (r (s j)) (.inr (.inr v)))
  · intro M u w hw
    exact wait_labels h (hn.sub (r ∘ s ∘ u)) a d (fun j => t (r (s (u j)))) w hw
  intro M u w hw
  apply Via.sumCases (fun j => pushBook (b (r (s (u j)))) k) (fun _ => Book.const Unit) w hw
    (fun j v => F (r (s (u j))) (.inr (.inr (.inr v))))
  · intro N v q hq
    exact push_labels h (hn.sub (r ∘ s ∘ u ∘ v)) a d (fun j => t (r (s (u (v j))))) q hq
  intro N v q _
  exact Via.fix (deadCode B k)

def requestLabels (h : ProgramLabels P B) :
    MixedLabels (fun n => requestTree (P n)) (Option (NodeCode B k)) (Token (ProgramToken B k)) := by
  have tok : Primrec (fun n => (tokenBook (h.chart n) k).keys) :=
    prim_sum.comp (prim_cart.comp h.keys (.const _)) (.const _)
  have q := prim_opt.comp h.keys
  have wa := prim_cart.comp q (prim_opt.comp tok)
  have pu := prim_cart.comp q (prim_cart.comp tok (.const (Book.const (Residue k)).keys))
  refine ⟨fun i => (nodeBook (h.chart i) k).opt,
    fun i => (Book.const Bool).prod (tokenBook (h.chart i) k).opt,
    prim_opt.comp (prim_sum.comp (.const _) (prim_sum.comp q
      (prim_sum.comp wa (prim_sum.comp pu (.const _))))),
    prim_cart.comp (.const _) (prim_opt.comp tok),.const (some
      (scanNode false ⟨0,divisor_positive k⟩ : NodeCode B k)),.const pairSigns,?_⟩
  intro J D _ z m hm p o a r hp ho
  let F := fun j w => rowLabel (nodeBook (h.chart (m j)) k).opt
    ((requestTree (P (m j))).next a w (o j) r)
  apply Via.optCases (fun j => nodeBook (h.chart (m j)) k) p hp F
  · exact Via.fix (r,(none : Option (NodeCode B k)),(0 : ℕ),([] : List (LetterOp 4)))
  intro L s w hw
  cases r
  · apply Via.fixedCases (f := fun l => (o (s l)).1) (ho.left.sub s)
      (fun l d => rowLabel (nodeBook (h.chart (m (s l))) k).opt
        ((requestTree (P (m (s l)))).next a (some (w l)) (d,(o (s l)).2) false))
    intro d
    have v := transfer_labels h (hm.sub s) a d (fun l => (o (s l)).2) (ho.right.sub s) w hw
    exact (Via.fix false).both (v.left.both ((Via.fix 1).both v.right))
  exact Via.fix (true,(none : Option (NodeCode B k)),(1 : ℕ),([] : List (LetterOp 4)))

end
end Parity
