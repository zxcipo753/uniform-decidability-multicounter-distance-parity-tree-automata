module
public import Parity.Contracts

@[expose] public section
namespace Parity
open scoped Classical
variable {X A R : Type} {E : Arena X A R} {n K : ℕ} {Z : Type*}

def Earlier (a : Z → Rank) (b : Z → ℕ) (z w : Z) :=
  a w < a z ∨ (a w = a z ∧ b w < b z)

theorem stay_tail {a : Z → Rank} {b : Z → ℕ} {z : ℕ → Z}
    (h : ∀ i, z (i+1) = z i ∨ Earlier a b (z i) (z (i+1))) :
    ∃ k, ∀ i, z (k+i+1) = z k ∧ ¬ Earlier a b (z (k+i)) (z (k+i+1)) := by
  obtain ⟨k,u⟩ := constant_tail (a ∘ z) (fun i => by
    rcases h i with e|l|⟨e,_⟩
    · simp [e]
    · exact l.le
    · exact e.le)
  have eq : ∀ i, a (z (k+i+1)) = a (z (k+i)) := fun i => (u (i+1)).trans (u i).symm
  obtain ⟨l,v⟩ := constant_tail (fun i => b (z (k+i))) (fun i => by
    rcases h (k+i) with e|r|⟨_,r⟩
    · change b (z (k+i+1)) ≤ _
      rw [e]
    · exact (r.ne (eq i)).elim
    · exact r.le)
  have no : ∀ i, ¬ Earlier a b (z (k+l+i)) (z (k+l+i+1)) := by
    intro i
    rw [Nat.add_assoc k l i]
    have r : b (z (k+(l+i)+1)) = b (z (k+(l+i))) := (v (i+1)).trans (v i).symm
    exact fun q => q.elim (fun t => t.ne (eq _)) (fun t => t.2.ne r)
  refine ⟨k+l,fun i => ⟨?_,no i⟩⟩
  induction i with
  | zero => exact (h _).resolve_right (no 0)
  | succ i ih => exact ((h _).resolve_right (no (i+1))).trans ih

-- A tag need only be recoverable locally. The component's ordinal is
-- determined by the point and slot, so it never occupies an extra cell.
structure Wiring (E : Arena X A R) (C : Terms X) (K : ℕ) (Z : Type*) where
  part : Z → Terms X
  width : Z → ℕ
  live : X → Z → Prop
  code : Z → ℕ → ℕ
  major : Z → Rank
  minor : Z → ℕ
  fits : ∀ x z i, live x z → i < width z → code z i < K
  unique : ∀ x z w i j, live x z → live x w → i < width z → j < width w →
    code z i = code w j → z = w ∧ i = j
  beginAt : ∀ x, C.start x → ∃ z, live x z ∧ (part z).start x
  send : ∀ x z y m, live x z → (∃ u r, E.offer x u ∧ E.dest x u r = some y) → (part z).give y m →
    C.give y m ∧ (C.keep y m →
      (live y z ∧ (part z).keep y m) ∨
      ∃ w, Earlier major minor z w ∧ live y w ∧ (part w).start y)

set_option maxHeartbeats 1200000 in
theorem assemble [Nonempty R] {C : Terms X} (W : Wiring E C K Z)
    (haveAll : ∀ z, Nonempty (Patch E n (W.width z) (W.part z))) :
    Nonempty (Patch E n K C) := by
  let P := fun z => Classical.choice (haveAll z)
  let atSlot := fun x i z j => W.live x z ∧ j < W.width z ∧ i = W.code z j
  let F := fun x i q => ∃ z j, atSlot x i z j ∧ (P z).valid x j q
  let L : Walk X := fun x i q p y k v =>
    ∃ z j w l, atSlot x i z j ∧ atSlot y k w l ∧
      ((w = z ∧ (P z).link x j q p y l v) ∨ Earlier W.major W.minor z w)
  have uniq : ∀ {x i z j w l}, atSlot x i z j → atSlot x i w l → z = w ∧ j = l :=
    fun h g => W.unique _ _ _ _ _ h.1 g.1 h.2.1 g.2.1 (h.2.2.symm.trans g.2.2)
  refine ⟨⟨F,L,?_,?_,?_,?_⟩⟩
  · rintro x i q ⟨z,j,⟨a,b,rfl⟩,_⟩
    exact W.fits _ _ _ a b
  · intro x s
    obtain ⟨z,a,b⟩ := W.beginAt x s
    obtain ⟨j,v⟩ := (P z).freshAt _ b
    exact ⟨W.code z j,fun q => ⟨z,j,⟨a,(P z).size _ _ _ (v q),rfl⟩,v q⟩⟩
  · intro x i u t o
    by_cases exist : ∃ z j, atSlot x i z j
    case neg =>
      refine ⟨Classical.ofNonempty,0,?_⟩
      rintro q ⟨z,j,a,_⟩
      exact (exist ⟨z,j,a⟩).elim
    obtain ⟨z,j,a⟩ := exist
    obtain ⟨r,k,hr⟩ := (P z).play x j u t o
    have localV : ∀ q, F x i q → (P z).valid x j q := by
      rintro q ⟨w,l,d,v⟩
      obtain ⟨rfl,rfl⟩ := uniq a d
      exact v
    let m := resetMark E x u r
    by_cases cont : ∃ y, E.dest x u r = some y ∧ (W.part z).give y m ∧ C.keep y m
    case neg =>
      refine ⟨r,0,fun q f h => ?_⟩
      have g := hr _ (localV q f) h
      exact ⟨g.1,fun y dst => ⟨(W.send _ _ _ _ a.1 ⟨u,r,o,dst⟩ (g.2 y dst).1).1,
        fun keep => (cont ⟨y,dst,(g.2 y dst).1,keep⟩).elim⟩⟩
    obtain ⟨y,dst,give,keep⟩ := cont
    have route := W.send _ _ _ _ a.1 ⟨u,r,o,dst⟩ give
    rcases route.2 keep with ⟨live,stay⟩|⟨w,drop,live,start⟩
    · refine ⟨r,W.code z k,fun q f h => ?_⟩
      have g := hr _ (localV q f) h
      refine ⟨g.1,fun y' d => ?_⟩
      obtain rfl := Option.some.inj (d.symm.trans dst)
      have next := (g.2 _ d).2 stay
      have dest := show atSlot _ (W.code z k) z k from ⟨live,(P z).size _ _ _ next.1,rfl⟩
      exact ⟨route.1,fun _ => ⟨⟨z,k,dest,next.1⟩,z,j,z,k,a,dest,Or.inl ⟨rfl,next.2⟩⟩⟩
    · obtain ⟨l,v⟩ := (P w).freshAt y start
      refine ⟨r,W.code w l,fun q f h => ⟨(hr _ (localV q f) h).1,fun y' d => ?_⟩⟩
      obtain rfl := Option.some.inj (d.symm.trans dst)
      have dest := show atSlot _ (W.code w l) w l from ⟨live,(P w).size _ _ _ (v (fresh 0)),rfl⟩
      exact ⟨route.1,fun _ => ⟨⟨w,l,dest,v _⟩,z,j,w,l,a,dest,Or.inr drop⟩⟩
  · intro x i q p walk win
    choose z j w l src dst step using walk
    have path : ∀ t, (z (t+1) = z t ∧ (P (z t)).link (x t) (j t) (q t) (p t)
        (x (t+1)) (j (t+1)) (q (t+1))) ∨ Earlier W.major W.minor (z t) (z (t+1)) := by
      intro t
      obtain ⟨e,b⟩ := uniq (src (t+1)) (dst t)
      rw [e,b]
      exact step t
    obtain ⟨k,s⟩ := stay_tail (a := W.major) (b := W.minor) (z := z)
      (fun t => (path t).imp And.left id)
    have fixed : ∀ t, z (k+t) = z k := by
      rintro (_|t)
      · rfl
      · exact (s t).1
    apply (P (z k)).loss (fun t => x (k+t)) (fun t => j (k+t)) (fun t => q (k+t))
      (fun t => p (k+t)) _ ((wins_tail (p := p) k (fun i h => by rw [Nat.add_sub_of_le h])).mp win)
    intro t
    rw [← fixed t]
    exact ((path _).resolve_right (s t).2).2

end Parity
