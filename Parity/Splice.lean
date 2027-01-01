module
public import Parity.Stable
public import Parity.Infinite

@[expose] public section
namespace Parity

variable {Q C : Type} {r n i j : ℕ} {w : ℕ → Letter Q C r}
  {p q : Q} {x y : C → ℕ} {u : Label C r}

def piece {A : Type} (w : ℕ → A) (i : ℕ) : ℕ → List A
  | 0 => []
  | l+1 => w i :: piece w (i+1) l

def AtStep (w : ℕ → Letter Q C r) (n : ℕ) (s : ℕ → Q) (v : ℕ → C → ℕ)
    (l : ℕ → Label C r) (j : ℕ) :=
  (w j).edge (s j) (s (j+1)) (l j) ∧ v (j+1) = updateAll (l j) (v j) ∧ ∀ c, v j c ≤ n

def AcceptFrom (w : ℕ → Letter Q C r) (n i : ℕ) (q : Q) (x : C → ℕ) :=
  ∃ (s : ℕ → Q) (v : ℕ → C → ℕ) (l : ℕ → Label C r),
    s i = q ∧ v i = x ∧ (∀ j ≥ i, AtStep w n s v l j) ∧
    Wins (fun j => (l j).1.val - 1)

def override {A : Type} (f : ℕ → A) (i : ℕ) (a : A) := fun j => if j = i then a else f j

theorem override_step {s : ℕ → Q} {v : ℕ → C → ℕ} {l : ℕ → Label C r}
    (h : AtStep w n s v l j) (lt : i < j) :
    AtStep w n (override s i q) (override v i x) (override l i u) j := by
  simpa [AtStep,override,lt.ne',show j+1 ≠ i by omega] using h

theorem fragment {len : ℕ} (h : Travel n (piece w i len) p x q y u) :
    ∃ (s : ℕ → Q) (v : ℕ → C → ℕ) (l : ℕ → Label C r),
      s i = p ∧ v i = x ∧ s (i+len) = q ∧ v (i+len) = y ∧
      (∀ j, i ≤ j → j < i+len → AtStep w n s v l j ∧ (l j).1 ≤ u.1) ∧
      (0 < u.1.val → ∃ j, i ≤ j ∧ j < i+len ∧ (l j).1 = u.1) := by
  induction len generalizing i p x u with
  | zero =>
    rw [piece] at h
    cases h
    exact ⟨fun _ => q,fun _ => y,fun _ => ⊥,rfl,rfl,rfl,rfl,
      by intros; omega,fun z => False.elim ((Nat.lt_irrefl 0) z)⟩
  | succ len ih =>
    rw [piece] at h
    cases h with
    | @cons _ _ _ _ z _ _ a b bd e t =>
      obtain ⟨s,v,l,si,vi,se,ve,steps,hit⟩ := ih t
      have endEq : i+len.succ = i+1+len := by omega
      refine ⟨override s i p,override v i x,override l i a,by simp [override],by simp [override],
        by simp [override,endEq,se,show i+1+len ≠ i by omega],
        by simp [override,endEq,ve,show i+1+len ≠ i by omega],?_,?_⟩
      · intro j lo hi
        rcases lo.eq_or_lt with rfl|lt
        · simp only [AtStep,override,↓reduceIte,show i+1 ≠ i by omega,si,vi]
          exact ⟨⟨e,trivial,bd⟩,le_sup_left⟩
        · obtain ⟨leg,le⟩ := steps j lt (by omega)
          refine ⟨override_step leg lt,?_⟩
          rw [override,ite_eq_right lt.ne']
          exact le.trans le_sup_right
      · change 0 < (max a.1 b.1).val → ∃ j, _ ∧ _ ∧ _ = max a.1 b.1
        intro pos
        rcases le_total b.1 a.1 with le|le
        · exact ⟨i,le_rfl,by omega,by simp [override,max_eq_left le]⟩
        · rw [max_eq_right le] at pos ⊢
          obtain ⟨j,l',h',m⟩ := hit pos
          exact ⟨j,by omega,by omega,by rw [override,ite_eq_right (by omega : j ≠ i),m]⟩

theorem prepend_piece {len : ℕ} (h : Travel n (piece w i len) p x q y u)
    (tail : AcceptFrom w n (i+len) q y) : AcceptFrom w n i p x := by
  induction len generalizing i p x u with
  | zero =>
    rw [piece] at h
    cases h; exact tail
  | succ len ih =>
    rw [piece] at h
    cases h with
    | @cons _ _ _ _ z _ _ a b bd e t =>
      rw [show i+len.succ = i+1+len by omega] at tail
      obtain ⟨s,v,l,si,vi,steps,win⟩ := ih t tail
      refine ⟨override s i p,override v i x,override l i a,by simp [override],by simp [override],?_,?_⟩
      · intro j lo
        rcases lo.eq_or_lt with rfl|lt
        · simp only [AtStep,override,↓reduceIte,show i+1 ≠ i by omega,si,vi]
          exact ⟨e,trivial,bd⟩
        · exact override_step (steps _ lt) lt
      · exact (wins_congr (i+1) (fun j hj => by simp [override,show j ≠ i by omega])).mpr win

theorem finite_peak {p : ℕ → ℕ} (m : ℕ) (bd : ∃ a, ∀ i ≥ a, p i ≤ m) : ∃ h, Peak p h := by
  induction m with
  | zero =>
    obtain ⟨a,u⟩ := bd
    exact ⟨0,⟨a,u⟩,fun j => ⟨j+a,by omega,Nat.eq_zero_of_le_zero (u _ (by omega))⟩⟩
  | succ m ih =>
    by_cases z : Often (fun j => p j = m+1)
    · exact ⟨_,bd,z⟩
    obtain ⟨a,u⟩ := bd
    obtain ⟨b,v⟩ := no_often z
    exact ih ⟨a+b,fun j hj => Nat.le_of_lt_succ
      ((u j (by omega)).lt_of_ne (v j (by omega)))⟩

theorem locate {cut : ℕ → ℕ} (inc : StrictMono cut) (start : cut 0 ≤ i) :
    ∃ a, cut a ≤ i ∧ i < cut (a+1) := by
  have h : ∃ a, i < cut (a+1) := ⟨i,(Nat.lt_succ_self _).trans_le (inc.id_le _)⟩
  refine ⟨Nat.find h,?_,Nat.find_spec h⟩
  cases e : Nat.find h with
  | zero => exact start
  | succ a =>
    by_contra! lt
    have z := Nat.find_min' h (m := a) lt
    omega

theorem splice {cut : ℕ → ℕ} (inc : StrictMono cut) {v : ℕ → C → ℕ}
    {u : ℕ → Label C r}
    (path : ∀ a, Travel n (piece w (cut a) (cut (a+1)-cut a)) q (v a) q (v (a+1)) (u a))
    (pos : ∀ a, 0 < (u a).1.val) (even : ∀ a, ((u a).1.val-1)%2 = 0) :
    AcceptFrom w n (cut 0) q (v 0) := by
  classical
  have blocks := fun a => fragment (path a)
  simp only [Nat.add_sub_of_le (inc.monotone (Nat.le_succ _))] at blocks
  choose S V L data using blocks
  let f := fun j => if h : cut 0 ≤ j then (locate inc h).choose else 0
  have idx : ∀ a j, cut a ≤ j → j < cut (a+1) → f j = a := by
    intro a j l h
    have lo := (inc.monotone (Nat.zero_le a)).trans l
    have z := (locate inc lo).choose_spec
    unfold f
    rw [dite_eq_left lo]
    exact Nat.le_antisymm (Nat.le_of_lt_succ (inc.lt_iff_lt.mp (z.1.trans_lt h)))
      (Nat.le_of_lt_succ (inc.lt_iff_lt.mp (l.trans_lt z.2)))
  have start := fun a => idx a _ le_rfl (inc (Nat.lt_succ_self _))
  let s := fun j => S (f j) j
  let x := fun j => V (f j) j
  let l := fun j => L (f j) j
  refine ⟨s,x,l,by simp only [s,start,(data 0).1],by simp only [x,start,(data 0).2.1],?_,?_⟩
  · intro j hj
    obtain ⟨a,lo,hi⟩ := locate inc hj
    have step := ((data a).2.2.2.2.1 j lo hi).1
    unfold AtStep s x l
    rw [idx a j lo hi]
    rcases (Nat.succ_le_of_lt hi).eq_or_lt with e|e
    · change j + 1 = cut (a+1) at e
      rw [e,start,(data (a+1)).1,(data (a+1)).2.1]
      unfold AtStep at step
      rw [e] at step
      change j + 1 = cut a.succ at e
      rw [← (data a).2.2.1,← (data a).2.2.2.1]
      exact step
    · rw [idx a (j+1) (by omega) e]
      exact step
  · obtain ⟨m,⟨b,bd⟩,hits⟩ := finite_peak (p := fun a => (u a).1.val-1) r
      ⟨0,fun j _ => by have := (u j).1.isLt; omega⟩
    obtain ⟨a,_,eq⟩ := hits 0
    refine ⟨m,eq ▸ even a,⟨cut b,?_⟩,?_⟩
    · intro j hj
      obtain ⟨a,lo,hi⟩ := locate inc ((inc.monotone (Nat.zero_le b)).trans hj)
      have ba := Nat.le_of_lt_succ (inc.lt_iff_lt.mp (hj.trans_lt hi))
      simp only [l]
      rw [idx a j lo hi]
      exact (Nat.sub_le_sub_right (Fin.le_iff_val_le_val.mp
        ((data a).2.2.2.2.1 j lo hi).2) 1).trans (bd a ba)
    · intro j
      obtain ⟨a,le,eq⟩ := hits j
      obtain ⟨t,lo,hi,hit⟩ := (data a).2.2.2.2.2 (pos a)
      refine ⟨t,le.trans ((inc.id_le a).trans lo),?_⟩
      simp only [l]
      rw [idx a t lo hi,hit]; exact eq

end Parity
