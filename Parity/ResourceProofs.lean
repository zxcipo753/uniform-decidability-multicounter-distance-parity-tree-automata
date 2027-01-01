module
public import Parity.ResourceTests
@[expose] public section
namespace Parity
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 65536

variable {k d : ℕ} {S Q O R : Type} {A : Mixed S Q O R k d} {a : RawTable k}

theorem from_port (f : TableIso A (interpretTable a)) (x : Port a) :
    ∃ s q o r, x = (f.letter s,f.state q,f.offer o,f.reply r) := by
  exact ⟨f.letter.symm x.1,f.state.symm x.2.1,f.offer.symm x.2.2.1,
    f.reply.symm x.2.2.2,by simp⟩

theorem direction_iso {A : Mixed S Q O Bool k d}
    (f : TableIso A (interpretTable a)) (h : ∀ s q o r, (A.next s q o r).1 = r) :
    byDirection a := by
  have card := Fintype.card_congr f.reply
  change Fintype.card Bool = Fintype.card (Fin (a.1.2.2.2+1)) at card
  rw [Fintype.card_bool,Fintype.card_fin] at card
  refine ⟨by omega,f.reply true,fun x => ?_⟩
  obtain ⟨s,q,o,r,rfl⟩ := from_port f x
  change ((interpretTable a).next _ _ _ _).1 = decide (f.reply r = f.reply true)
  rw [(f.step s q o r).1,h]
  simp

def finished {Q : Type} {k : ℕ} (x : Phase Q k) : Bool :=
  match x with
  | some (.inr (.inr _)) => true
  | _ => false

theorem one_budget (P : Program Q k) (a tag : Bool) (s : Option (Flags k))
    (q : Phase Q k) (o : Pick k × Bool) (r : Opp k a) :
    let e := (oneTree P a tag).next s q o r
    within (fun _ => finished q) (fun _ => finished e.2.1) (e.2.2.2.map letterOf) := by
  let e := (oneTree P a tag).next s q o r
  have empty : within (fun _ => finished q) (fun _ => finished e.2.1) [] := by
    simp only [within,noClear,hits,List.not_mem_nil,false_implies,implies_true,List.foldl_nil,
      Nat.add_zero,true_and]
    cases h : finished q with
    | false => simp
    | true =>
      obtain ⟨b,he⟩ : ∃ b, q = resultOf b := by
        rcases q with _|⟨_|(_|b)⟩ <;> first | contradiction | exact ⟨b,rfl⟩
      obtain ⟨⟨v,ev⟩,_⟩ := (one_shape P a tag).2.2 s b o r
      unfold e
      rw [he,ev]
      exact fun _ => le_rfl
  have step (u : List (LetterOp 2)) (hu : noClear u) (hz : ∀ j, hits j u = 0) :
      within (fun _ => finished q) (fun _ => finished e.2.1) u :=
    ⟨hu,fun j => by rw [hz]; exact empty.2 j⟩
  have report (u : List (LetterOp 2)) (hu : noClear u) (hz : ∀ j, hits j u ≤ 1)
      (endq : ∃ b, e.2.1 = resultOf b) (ne : e.2.2.2 ≠ []) :
      within (fun _ => finished q) (fun _ => finished e.2.1) u := by
    have off : finished q = false := by
      rcases q with _|⟨_|(_|b)⟩ <;> first | rfl | exact (ne ((one_shape P a tag).2.2 s b o r).2).elim
    obtain ⟨b,hb⟩ := endq
    rw [off,hb]
    exact ⟨hu,fun j => by simpa [finished,resultOf] using hz j⟩
  change within _ (fun _ => finished e.2.1) (e.2.2.2.map letterOf)
  have shape : oneBatch e.2.1 e.2.2.2 := (one_shape P a tag).2.1 s q o r
  rcases shape with (l|l|l|l)|⟨last,l|l|l⟩
  · rw [l]; exact empty
  all_goals rw [l]
  · apply step <;> simp [noClear,hits,letterOf]
  · apply step <;> simp [noClear,hits,letterOf]
  · apply step <;> simp [noClear,hits,letterOf,bothUp]
  all_goals refine report _ ?_ ?_ last (by rw [l]; simp [testNow])
  all_goals first | (simp [noClear,letterOf,testNow]; done) |
    (intro j; rcases show j = 0 ∨ j = 1 by omega with rfl|rfl <;> decide)

theorem single_iso {a : RawTable 2} (P : Program Q k) (alt tag : Bool)
    (f : TableIso (oneTree P alt tag) (interpretTable a)) : singlePair a := by
  refine ⟨f.signs,fun q => (true,fun _ => finished (f.state.symm q)),rfl,fun x => ?_⟩
  obtain ⟨s,q,o,r,rfl⟩ := from_port f x
  have h := f.step s q o r
  simp only [edgeCode,h.2.1,h.2.2.2,Equiv.symm_apply_apply]
  have v := one_budget P alt tag s q o r
  exact ⟨v.1,fun _ => ⟨trivial,v⟩⟩

theorem two_iso [DecidableEq Q] {a : RawTable 4} (P : Program Q k)
    (f : TableIso (requestTree P) (interpretTable a)) : twoPair a := by
  obtain ⟨_,dir,off,sink,reach⟩ := request_shape P
  refine ⟨f.signs,direction_iso f dir,f.state none,fun x => ?_⟩
  obtain ⟨s,q,o,r,rfl⟩ := from_port f x
  have h := f.step s q o r
  simp only [edgeCode,spineRule,h.1,h.2.1,h.2.2.1,h.2.2.2,dir,Fin.val_inj,
    f.state.injective.eq_iff]
  refine ⟨?_,?_,?_⟩
  · rintro rfl; rw [sink]; exact ⟨rfl,rfl,rfl⟩
  · intro ne
    obtain ⟨x,rfl⟩ := Option.ne_none_iff_exists'.mp (show q ≠ none from fun g => ne (by rw [g]))
    rw [reach]; rfl
  rintro rfl
  rw [(off s q o).1,(off s q o).2]
  exact ⟨rfl,rfl⟩


def dest (a : RawTable 2) (x : Port a) : TabState a :=
  ((interpretTable a).next x.1 x.2.1 x.2.2.1 x.2.2.2).2.1

-- Each step ranges over every letter, offer and reply, including losing moves.
inductive ReportWalk (a : RawTable 2) (j : Fin 2) : TabState a → ℕ → Prop
  | root : ReportWalk a j (interpretTable a).start 0
  | step (x : Port a) {m} : ReportWalk a j x.2.1 m →
    ReportWalk a j (dest a x) (m + hits j (edgeCode a x).2.2.2)

theorem single_exact (a : RawTable 2) :
    singlePair a ↔ a.2.2.2.1 = pairTest ∧ (∀ x : Port a, noClear (edgeCode a x).2.2.2) ∧
      ∀ j q m, ReportWalk a j q m → m ≤ 1 := by
  constructor
  · rintro ⟨sg,f,h,g⟩
    refine ⟨sg,fun x => (g x).1,fun j q m w => ?_⟩
    have u : (f q).1 = true ∧ m ≤ ((f q).2 j).toNat := by
      induction w with
      | root => exact ⟨h,Nat.zero_le _⟩
      | step x _ ih =>
        obtain ⟨act,_,cost⟩ := (g x).2 ih.1
        exact ⟨act,le_trans (Nat.add_le_add_right ih.2 _) (cost j)⟩
    exact le_trans u.2 (by cases (f q).2 j <;> decide)
  rintro ⟨sg,clear,bound⟩
  let live := fun q => ∀ j, ∃ m, ReportWalk a j q m
  let f := fun q => (decide (live q),fun j => decide (ReportWalk a j q 1))
  refine ⟨sg,f,decide_eq_true (fun _ => ⟨0,.root⟩),fun x => ⟨clear x,fun h => ?_⟩⟩
  have l : live x.2.1 := of_decide_eq_true h
  have go (j) {m} (w : ReportWalk a j x.2.1 m) :
      ReportWalk a j (dest a x) (m + hits j (edgeCode a x).2.2.2) := .step x w
  refine ⟨decide_eq_true (fun j => (l j).elim fun _ w => ⟨_,go j w⟩),clear x,fun j => ?_⟩
  have start : ReportWalk a j x.2.1 ((f x.2.1).2 j).toNat := by
    by_cases yes : ReportWalk a j x.2.1 1
    · simp [f,yes]
    obtain ⟨m,w⟩ := l j
    have := bound _ _ _ w
    have ne : m ≠ 1 := by rintro rfl; contradiction
    rw [show ((f x.2.1).2 j).toNat = m by simp [f,yes]; omega]
    exact w
  have walk := go j start
  generalize ((f x.2.1).2 j).toNat + hits j (edgeCode a x).2.2.2 = m at walk ⊢
  have := bound _ _ _ walk
  change m ≤ ((f (dest a x)).2 j).toNat
  rcases show m = 0 ∨ m = 1 by omega with rfl|rfl
  · exact Nat.zero_le _
  simp [f,walk]

end
end Parity
