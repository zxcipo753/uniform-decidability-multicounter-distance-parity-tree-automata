module
public import Parity.Inclusion

@[expose] public section
namespace Parity
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1600000
variable {S Q O R I Z U V : Type} {k d l e n b : ℕ}
  [Fintype S] [DecidableEq S] [Fintype Q] [DecidableEq Q] [Fintype O] [DecidableEq O]
  [Fintype R] [DecidableEq R] [Fintype Z] [DecidableEq Z] [Fintype U]
  [DecidableEq U] [Fintype V] [DecidableEq V]

def atRight (B : TreeAut S Z U V l e) (b : ℕ) (W : Type) (label : W → S) :=
  guardMachine label B (pack (k := l) b 0) b

def pairedMachine [Fintype I] [DecidableEq I] (A : TreeAut S Q O R k d)
    (B : TreeAut S Z U V l e) (i : I) (n b : ℕ) :=
  pairMachine (atRight B b (Ann S Q O R I) Prod.fst)
    (capMachine (A.start,i) (pairedLetter A)
      (fun w => treeEdges A (w.1.1,w.2)) n) (fun a c => !a || c)

def includeLevel (A : TreeAut S Q O R k d) (B : TreeAut S Z U V l e) (n b : ℕ) :=
  decideGame (pairedMachine A B (pack (k := k) n 0) n b)

def relativeDecision (A : TreeAut S Q O R k d) (B : TreeAut S Z U V l e) (b : ℕ) :=
  decideWord (A.start,rootSlot A) (pairedLetter A) (fun w => treeEdges A (w.1.1,w.2))
    (atRight B b (Ann S Q O R (Slots Q k d)) Prod.fst)

def relativeCap (_A : TreeAut S Q O R k d) (B : TreeAut S Z U V l e) (b : ℕ) :=
  H k (serialWidth Q k) d
    (wordCutoff (Q × Slots Q k d) (Fin k) (d+1)
      (atRight B b (Ann S Q O R (Slots Q k d)) Prod.fst))

variable [Nonempty V] [Nonempty R]

theorem include_level (A : TreeAut S Q O R k d) (B : TreeAut S Z U V l e) (n b : ℕ) :
    includeLevel A B n b = true ↔ ∀ t, D B t b → D A t n := by
  rw [includeLevel,decide_game]
  let i := pack (k := k) n 0
  let j := pack (k := l) b 0
  have eq : ∀ w, reads (pairedMachine A B i n b) w ↔ comparisonTarget A B i j n b w := by
    intro w
    rw [pairedMachine,reads_implies]
    exact imp_congr_right fun _ => fixed_compiled (A.start,i) (pairedLetter A)
      (fun z => treeEdges A (z.1.1,z.2)) n w
  rw [reactive_congr eq]
  exact ⟨inclusion_upper (capped_compression A n) id id (fun _ => rfl) rfl,
    inclusion_lower i j⟩

theorem relative_decision (A : TreeAut S Q O R k d) (B : TreeAut S Z U V l e) (b : ℕ) :
    (relativeDecision A B b = true ↔ ∃ n, ∀ t, D B t b → D A t n) ∧
    (relativeDecision A B b = true → ∀ t, D B t b → D A t (relativeCap A B b)) := by
  let i := rootSlot A
  let j := pack (k := l) b 0
  let G := atRight B b (Ann S Q O R (Slots Q k d)) Prod.fst
  have pos : ∀ (w : Double (Ann S Q O R (Slots Q k d)) Z (BVec l b) U V) x y a,
      (pairedLetter A w).edge x y a → 0 < a.1.val :=
    fun w => tree_positive A (w.1.1,w.2)
  have dec : relativeDecision A B b = true ↔ ∃ n, Reactive (comparisonTarget A B i j n b) :=
    decide_word (A.start,i) (pairedLetter A) (fun w => treeEdges A (w.1.1,w.2)) G pos
  have up : relativeDecision A B b = true → ∀ t, D B t b → D A t (relativeCap A B b) :=
    fun yes => inclusion_upper (uniform_compression A i _) id id (fun _ => rfl) rfl
      ((word_cutoff (A.start,i) (pairedLetter A) G pos).mp (dec.mp yes))
  exact ⟨⟨fun h => ⟨_,up h⟩,fun ⟨n,h⟩ => dec.mpr ⟨n,inclusion_lower i j h⟩⟩,up⟩

end Parity
