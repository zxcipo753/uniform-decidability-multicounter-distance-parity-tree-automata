module
public import Parity.ScannerLabels
@[expose] public section
namespace Parity
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 65536

variable {k : ℕ} {B X : Type}
abbrev Residue (k : ℕ) := Fin (regDivisor k)
abbrev OpTag (k : ℕ) := (Flags k × OpRow k) ⊕ Fin k
def tokenBook (b : Book X B) (k : ℕ) :=
  (b.prod (Book.const (Flags k × OpRow k))).sum (Book.const (Fin k))

def selectOp (x : Bool × OpTag k) : Unary (Residue k) :=
  match x.2 with
  | .inl (z,u) => encodeMove x.1 z u
  | .inr j => divideDigit j

def tokenData (x : ProgramToken X k) : Option X × OpTag k :=
  match x with
  | .inl (q,z,u) => (some q,.inl (z,u))
  | .inr j => (none,.inr j)

theorem token_prim (k : ℕ) (B : Type) [Primcodable B] :
    Primrec (tokenData (X := B) (k := k)) := by
  let f := fun s : ProgramToken B k =>
    Sum.casesOn (motive := fun _ => Option B × OpTag k) s
      (fun e => (some e.1,.inl e.2)) (fun i => (none,.inr i))
  have pr : Primrec f :=
    Primrec.sumCasesOn .id
      ((Primrec.option_some.comp (Primrec.fst.comp .snd)).pair
        (Primrec.sumInl.comp (Primrec.snd.comp .snd)))
      ((Primrec.const none).pair (Primrec.sumInr.comp .snd))
  exact pr.of_eq fun x => by cases x <;> rfl

theorem arc_op [DecidableEq X] (P : Program X k) (q : Option X) (b : Book X B) (t : ProgramToken X k) :
    (controlGraph P).machine q t =
      selectOp (mayClear P q,(tokenData ((tokenBook b k).key t)).2) ∧
    b.opt.key ((controlGraph P).target q t) = (tokenData ((tokenBook b k).key t)).1 := by
  cases t <;> exact ⟨rfl,rfl⟩

variable {I C : Type} [Primcodable C] {c : I → C} {n : I → ℕ}
    {Q : ℕ → Type} {P : ∀ n, Program (Q n) k} [Primcodable B] [Nonempty B]

theorem clear_labels (h : ProgramLabels P B) (hn : Via c n)
    (q : ∀ i, Option (Q (n i))) (hq : Via c (fun i => (h.chart (n i)).opt.key (q i))) :
    Via c (fun i => mayClear (P (n i)) (q i)) := by
  apply Via.optCases (fun i => h.chart (n i)) q hq (fun i => mayClear (P (n i)))
  · exact Via.fix true
  intro J r y hy
  exact h.signal _ (hn.sub r) y hy

variable [NeZero k] [∀ m, DecidableEq (Q m)]
theorem enabled_labels (h : ProgramLabels P B) (hn : Via c n)
    (q : ∀ i, Option (Q (n i))) (hq : Via c (fun i => (h.chart (n i)).opt.key (q i)))
    (t : ∀ i, ProgramToken (Q (n i)) k)
    (ht : Via c (fun i => (tokenBook (h.chart (n i)) k).key (t i))) :
    Via c (fun i => (controlGraph (P (n i))).enabled (q i) (t i)) := by
  let F := fun i p u => (controlGraph (P (n i))).enabled p u
  apply Via.sumCases (fun i => (h.chart (n i)).prod (Book.const (Flags k × OpRow k)))
    (fun _ => Book.const (Fin k)) t ht (fun i => F i (q i))
  · intro J r y hy
    apply Via.optCases (fun j => h.chart (n (r j))) (fun j => q (r j)) (hq.sub r)
      (fun j p => F (r j) p (.inl (y j)))
    · exact Via.fix false
    intro L s x hx
    apply Via.fixedCases (f := fun l => (y (s l)).2.1) (hy.right.left.sub s)
      (fun l z => F (r (s l)) (some (x l)) (.inl ((y (s l)).1,z,(y (s l)).2.2)))
    intro z
    have row := h.step _ (hn.sub (r ∘ s)) x z hx
    have rhs := ((hy.left.sub s).both (hy.right.right.sub s)).someKey
    exact (row.rel rhs Primrec.eq).dec.eqv fun l => by
      let b := ((h.chart (n (r (s l)))).prod (Book.const (OpRow k))).opt
      apply Bool.eq_iff_iff.mpr
      let left := (P (n (r (s l)))).next (x l) z
      let right := some ((y (s l)).1,(y (s l)).2.2)
      change decide (b.key left = b.key right) = true ↔ decide (left = right) = true
      simp only [decide_eq_true_eq,b.inj.eq_iff]
  intro J r _ _
  exact clear_labels h (hn.sub r) _ (hq.sub r)

theorem permit_labels (h : ProgramLabels P B) (hn : Via c n)
    (q : ∀ i, Option (Q (n i))) (hq : Via c (fun i => (h.chart (n i)).opt.key (q i)))
    (t : ∀ i, Option (ProgramToken (Q (n i)) k))
    (ht : Via c (fun i => (tokenBook (h.chart (n i)) k).opt.key (t i))) :
    Via c (fun i => permitArc (controlGraph (P (n i))) (q i) (t i)) := by
  apply Via.optCases (fun i => tokenBook (h.chart (n i)) k) t ht
    (fun i => permitArc (controlGraph (P (n i))) (q i))
  · exact clear_labels h hn q hq
  intro J r y hy
  exact enabled_labels h (hn.sub r) _ (hq.sub r) y hy

end
end Parity
