module
public import Parity.MixedBounds

@[expose] public section
namespace Parity
variable {S Q O R : Type} {d k : ℕ}

def flipAut (A : TreeAut S Q O R 0 d) : TreeAut S Q (O → R) O 0 (d+1) :=
  ⟨A.start,fun a q f o =>
    let e := A.next a q o (f o)
    (e.1,e.2.1,e.2.2.1.succ,e.2.2.2)⟩

theorem flipped_rule (A : TreeAut S Q O R 0 d) (t : Tree S) (x : AtNode Q 0 0)
    (T : ℕ → AtNode Q 0 0 → Prop) :
    dual (blockRule (flipAut A) t 0) x T ↔ blockRule A t 0 x (fun j => T (j+1)) := by
  classical
  simp only [dual,blockRule,flipAut,show ∀ P : Fin 0 → Prop, (∀ i, P i) = True from
    fun _ => propext ⟨fun _ => trivial,fun _ i => Fin.elim0 i⟩,true_implies]
  push Not
  constructor
  · rintro ⟨f,h⟩ o
    exact ⟨f o,h o⟩
  intro h
  choose f hf using h
  exact ⟨f,hf⟩

theorem flip_exact [Nonempty R] [Nonempty O] (A : TreeAut S Q O R 0 d) (t : Tree S) :
    D (flipAut A) t 0 ↔ ¬ D A t 0 := by
  have eq : ∀ {X Y U : Type} {j : ℕ} [Nonempty U] (B : TreeAut S X Y U 0 j),
      D B t 0 ↔ ∃ V, V ([],initial B 0) ∧ Region (dual (blockRule B t 0)) (j+1) True V := by
    intro X Y U j _ B
    simpa only [Controls,sideRule,↓reduceIte,eq_self,iff_true] using
      (controls_iff (A := B) (t := t) (b := 0) true).symm
  rw [eq]
  constructor
  · rintro ⟨V,root,T,l,c,w⟩
    apply refuting_region (U := V) (A := A) (b := 0) root
    refine ⟨fun x p => T x (p+1),fun x h => (flipped_rule A t x (T x)).mp (l x h),
      fun x p y h lt d' => c x (p+1) y h (by omega) d',?_⟩
    intro x p path
    have yes := (w x (fun i => p i + 1)
      (fun i => ⟨(path i).1,Nat.succ_lt_succ (path i).2.1,(path i).2.2⟩)).mpr trivial
    exact iff_false_intro ((wins_next (d := d)
      (fun i => Nat.le_of_lt_succ (path i).2.1)).mp yes)
  intro no
  obtain ⟨V,root,T,l,c,w⟩ := fixed_defender no
  let U := fun x j y => 0 < j ∧ T x (j-1) y
  refine ⟨V,root,U,?_,?_,?_⟩
  · intro x h
    rw [flipped_rule]
    simpa only [U,Nat.succ_pos,true_and,Nat.add_sub_cancel] using l x h
  · rintro x p y h lt ⟨pos,e⟩
    exact c _ _ _ h (by omega) e
  intro x p path
  let q := fun i => p i - 1
  have bd : ∀ i, q i ≤ d := by
    intro i
    have := (path i).2.1
    unfold q; omega
  have lose := (w x q (fun i => ⟨(path i).1,Nat.lt_succ_of_le (bd i),(path i).2.2.2⟩)).mp
  have same : (fun i => q i + 1) = p := funext fun i => Nat.sub_add_cancel (path i).2.2.1
  exact iff_true_intro (same ▸ (wins_next bd).mpr lose)

theorem dual_level [Nonempty R] [Nonempty O] (A : Mixed S Q O R k d) (t : Tree S) (n : ℕ) :
    D (flipAut (saturate A n)) t 0 ↔ ¬ mixedLevel A t n := by
  rw [flip_exact,saturation_exact]

end Parity
