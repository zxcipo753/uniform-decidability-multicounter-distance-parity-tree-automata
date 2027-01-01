module
public import Parity.Cuts

@[expose] public section
namespace Parity
open scoped Classical

variable {Q C : Type} {r n N i j k : ℕ}
  {x : ℕ → Letter Q C r} {f : Letter Q C r}
  {w : ℕ → List (Letter Q C r)}

def spanWord {A : Type} (b : ℕ → List A) (i : ℕ) : ℕ → List A
  | 0 => []
  | j+1 => if i ≤ j then spanWord b i j ++ b j else []

theorem span_empty {A : Type} (b : ℕ → List A) (i : ℕ) : spanWord b i i = [] := by
  cases i <;> simp [spanWord]

theorem span_one {A : Type} (b : ℕ → List A) (i : ℕ) : spanWord b i (i+1) = b i := by
  simp [spanWord,span_empty]

theorem span_split {A : Type} (b : ℕ → List A) (ij : i ≤ j) (jk : j ≤ k) :
    spanWord b i k = spanWord b i j ++ spanWord b j k := by
  induction k, jk using Nat.le_induction with
  | base => simp [span_empty]
  | succ k h ih => simp only [spanWord,ij.trans h,h,↓reduceIte,ih,List.append_assoc]

theorem realizes_mono {a b : ℕ} {W : List (Letter Q C r)}
    (h : Realizes a W f) (ab : a ≤ b) : Realizes b W f := by
  intro p q l z
  obtain ⟨y,t⟩ := h _ _ _ z
  exact ⟨y,raise_bound t ab⟩

theorem repeat_stable (ff : f*f = f) (st : sharp good f = f)
    (xs : List (List (Letter Q C r))) (ne : xs ≠ [])
    (each : ∀ W ∈ xs, Realizes n W f) : Realizes (3*n) xs.flatten f := by
  cases xs with
  | nil => contradiction
  | cons A rest =>
    have a := each A (by simp)
    cases rest using List.reverseRec with
    | nil => simpa using realizes_mono a (show n ≤ 3*n by omega)
    | append_singleton ms B =>
      have b := each B (by simp)
      by_cases m : ms = []
      · subst ms
        have h := product_realizes a b
        rw [ff] at h
        simpa using realizes_mono h (show n+n ≤ 3*n by omega)
      · have h := sharp_realizes ms m a b (fun z e => each z (by simp [e]))
        rw [st] at h
        simpa using h

-- Cut at each occurrence, retaining the colour from the full list.
theorem split_repetitions {D : Type} (col : ℕ → D) (z : D)
    (i j : ℕ) (ij : i < j) (ci : col i = z) (cj : col j = z)
    (piece : ∀ s t, i ≤ s → s < t → t ≤ j → col s = z → col t = z →
      (∀ m, s < m → m < t → col m ≠ z) → Realizes n (spanWord w s t) f) :
    ∃ xs : List (List (Letter Q C r)), xs ≠ [] ∧ spanWord w i j = xs.flatten ∧
      ∀ W ∈ xs, Realizes n W f := by
  by_cases h : ∃ m, i < m ∧ m < j ∧ col m = z
  · let t := Nat.find h
    obtain ⟨a,b,c⟩ := Nat.find_spec h
    have first : Realizes n (spanWord w i t) f := piece _ _ le_rfl a b.le ci c
      (fun m l u e => (Nat.not_le.mpr u) (Nat.find_min' h ⟨l,u.trans b,e⟩))
    obtain ⟨ys,_,eq,rw'⟩ := split_repetitions col z t j b c cj
      (fun s u l => piece s u (a.le.trans l))
    refine ⟨spanWord w i t :: ys,by simp,?_,?_⟩
    · rw [span_split w a.le b.le,List.flatten_cons,← eq]
    · intro W hw
      rcases List.mem_cons.mp hw with e|e
      · exact e.symm ▸ first
      · exact rw' W e
  · exact ⟨[spanWord w i j],by simp,by simp,by
      simpa using piece i j le_rfl ij le_rfl ci cj (fun m l u e => h ⟨m,l,u,e⟩)⟩
termination_by j-i
decreasing_by omega

def StableAt (g : Letter Q C r) :=
  ∀ f, Below g f → Below f g → f*f = f → sharp good f = f

variable [Finite Q] [Finite C]

set_option maxHeartbeats 800000 in
theorem colour_estimate (h : InClass x N) (stable : StableAt (interval x 0 N))
    (single : ∀ a < N, Realizes n (w a) (x a))
    (d : ℕ) (S : Finset (Letter Q C r × Letter Q C r)) (size : S.card ≤ d)
    (i j : ℕ) (ij : i < j) (jn : j ≤ N)
    (cols : ∀ a, i < a → a < j → colour x N a ∈ S) :
    Realizes (5^d*n) (spanWord w i j) (interval x i j) := by
  induction d generalizing S i j with
  | zero =>
    have e : j = i+1 := by
      by_contra e
      have := Finset.card_pos.mpr ⟨_,cols (i+1) (by omega) (by omega)⟩
      omega
    subst j
    rw [span_one,interval_one,Nat.pow_zero,Nat.one_mul]
    exact single i jn
  | succ d ih =>
    by_cases e : j = i+1
    · subst j
      rw [span_one,interval_one]
      exact realizes_mono (single i jn) (Nat.le_mul_of_pos_left n (Nat.pow_pos (by decide)))
    let a := i+1
    let z := colour x N a
    have aj : a < j := by unfold a; omega
    have mem : z ∈ S := cols a (Nat.lt_succ_self i) aj
    have less : (S.erase z).card ≤ d := by rw [Finset.card_erase_of_mem mem]; omega
    let B := 5^d*n
    have small : ∀ s t, i ≤ s → s < t → t ≤ j →
        (∀ m, s < m → m < t → colour x N m ≠ z) →
        Realizes B (spanWord w s t) (interval x s t) := by
      intro s t l u v no
      apply ih _ less s t u (v.trans jn)
      exact fun m g b => Finset.mem_erase.mpr ⟨no m g b,cols m (l.trans_lt g) (b.trans_le v)⟩
    let P := fun b => b < j ∧ colour x N b = z
    let b := Nat.findGreatest P j
    have pa : P a := ⟨aj,rfl⟩
    have ab : a ≤ b := Nat.le_findGreatest aj.le pa
    obtain ⟨bj,cb⟩ := show P b from Nat.findGreatest_spec aj.le pa
    have first := small i a le_rfl (Nat.lt_succ_self i) aj.le (by unfold a; intros; omega)
    have last := small b j ((Nat.le_succ i).trans ab) bj le_rfl
      (fun m u v eq => (Nat.not_le.mpr u) (Nat.le_findGreatest v.le (show P m from ⟨v,eq⟩)))
    rw [Nat.pow_succ,Nat.mul_comm (5^d),Nat.mul_assoc,span_split w (Nat.le_succ i) aj.le,
      split_interval x (Nat.le_succ i) aj.le]
    rcases ab.eq_or_lt with same|lt
    · rw [← same] at last
      exact realizes_mono (product_realizes first last) (show B+B ≤ 5*B by omega)
    obtain ⟨ff,unique⟩ := cuts h lt (bj.le.trans jn) (p := z.1) (q := z.2) rfl cb
    have st := stable _ (factor_below x lt.le (bj.le.trans jn))
      (factor_above h lt (bj.le.trans jn)) ff
    have pieces : ∀ s t, a ≤ s → s < t → t ≤ b → colour x N s = z → colour x N t = z →
        (∀ m, s < m → m < t → colour x N m ≠ z) →
        Realizes B (spanWord w s t) (interval x a b) := by
      intro s t l u v cs ct no
      rw [← unique s t u (by omega) cs ct]
      exact small s t ((Nat.le_succ i).trans l) u (v.trans bj.le) no
    obtain ⟨xs,ne,eq,rw'⟩ := split_repetitions (colour x N) z a b lt rfl cb pieces
    have mid := repeat_stable ff st xs ne rw'
    rw [← eq] at mid
    rw [span_split w lt.le bj.le,split_interval x lt.le bj.le]
    exact realizes_mono (product_realizes first (product_realizes mid last))
      (show B+(3*B+B) ≤ 5*B by omega)

theorem stable_cuts (h : InClass x N) (stable : StableAt (interval x 0 N))
    (single : ∀ a < N, Realizes n (w a) (x a))
    (ij : i < j) (jn : j ≤ N) :
    Realizes (5^(Nat.card (Letter Q C r)^2)*n) (spanWord w i j) (interval x i j) := by
  let _ := Fintype.ofFinite (Letter Q C r)
  apply colour_estimate h stable single _ Finset.univ _ i j ij jn (by simp)
  simp [Nat.card_eq_fintype_card,pow_two]

end Parity
