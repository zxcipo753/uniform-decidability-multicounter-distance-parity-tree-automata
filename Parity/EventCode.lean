module
public import Parity.ClearDigits

@[expose] public section
namespace Parity
set_option maxHeartbeats 1600000
variable {Q : Type} {k n m : ℕ}

-- Labels along a finite control path. Stopping at a marked state enters
-- the clearing loop. Continuing consumes one factor of two at each mark.
inductive CodePath (P : Program Q k) : Q → UWord k → Prop
  | stop {q l} : P.event q = true → clearing l → CodePath P q l
  | move {q r z u l} : P.next q z = some (r,u) → CodePath P r l →
      CodePath P q (encodeMove (P.event q) z u :: l)

def eventCount (P : Program Q k) : ℕ → ℕ
  | 0 => 0
  | i+1 => eventCount P i + (P.event (computation P i).1).toNat

theorem count_step (P : Program Q k) (i : ℕ) :
    2 ^ eventCount P (i+1) = 2 ^ eventCount P i * eventFactor (P.event (computation P i).1) := by
  rw [eventCount,pow_add]
  cases P.event (computation P i).1 <;> rfl

theorem path_sound (P : Program Q k) (q : Q) (l : UWord k) (path : CodePath P q l)
    (i c : ℕ) (cur : (computation P i).1 = q) (live : Live P i) (cop : unrelated k c)
    (paid : Process n l (c*regCode (computation P i).2)) :
    ∃ j, EventAt P j ∧ 2^eventCount P i * c = 2^eventCount P j := by
  induction path generalizing i c with
  | stop ev cl =>
    have h := residual_persists _ cl cop paid
    exact ⟨i,⟨live,cur.symm ▸ ev⟩,by rw [h,Nat.mul_one]⟩
  | @move q r z u l label _ ih =>
    obtain ⟨y,pay,rest⟩ := paid
    rw [← cur] at label pay
    obtain ⟨ins,nxt,a,eq,d,hy⟩ := advance_code P (computation P i) z r u label cop y
      ((transfer_iff ..).mp pay).2
    have live' : Live P (i+1) := by
      intro j lt
      by_cases e : j = i
      · rw [e,ins]; simp
      exact live j (by omega)
    subst y
    obtain ⟨j,h,e⟩ := ih (i+1) a nxt live' d rest
    refine ⟨j,h,?_⟩
    rw [← e,count_step,eq,Nat.mul_assoc]

def programWords (P : Program Q k) (x : ℕ) (l : UWord k) :=
  0 < x ∧ unrelated k x ∧ CodePath P P.start l

theorem event_sound (P : Program Q k) (x n : ℕ) (h : LengthLevel (programWords P) x n) :
    ∃ j, EventAt P j ∧ x = 2^eventCount P j := by
  obtain ⟨l,⟨_,cop,path⟩,paid⟩ := h
  have pay : Process n l (x*regCode (computation P 0).2) := by
    rw [show regCode (computation P 0).2 = 1 from code_zero,Nat.mul_one]
    exact paid
  simpa only [eventCount,pow_zero,Nat.one_mul] using
    path_sound P P.start l path 0 x rfl (fun _ h => by omega) cop pay

theorem path_complete (P : Program Q k) (endAt : EventAt P m) (i : ℕ) (l : i ≤ m) :
    ∃ w : UWord k, CodePath P (computation P i).1 w ∧
      ∃ n, Process n w (2^(eventCount P m - eventCount P i) * regCode (computation P i).2) := by
  induction l using Nat.decreasingInduction with
  | self =>
    obtain ⟨w,cl,n,ok⟩ := clear_code (computation P m).2
    exact ⟨w,.stop endAt.2 cl,n,by simpa using ok⟩
  | of_succ i lt ih =>
    obtain ⟨w,path,n,paid⟩ := ih
    let r := computation P i
    let z := fun j => decide (r.2 j = 0)
    have alive := endAt.1 i lt
    obtain ⟨⟨q,u⟩,ins⟩ := Option.ne_none_iff_exists'.mp alive
    have label : P.next r.1 z = some (q,u) := ins
    have eq : computation P (i+1) = (q,digitStep r.2 u) := by
      rw [computation,advanceRecord,ins]
      rfl
    rw [eq] at path paid
    let c := 2^(eventCount P m - eventCount P i)
    let a := 2^(eventCount P m - eventCount P (i+1))
    let x := c * regCode r.2
    let y := a * regCode (digitStep r.2 u)
    have splitC : c = eventFactor (P.event r.1) * a := by
      have mono : Monotone (eventCount P) :=
        monotone_nat_of_le_succ fun j => by rw [eventCount]; omega
      have lo : eventCount P (i+1) ≤ eventCount P m := mono lt
      have sums : eventCount P m - eventCount P i =
          (P.event r.1).toNat + (eventCount P m - eventCount P (i+1)) := by
        change _ = (P.event (computation P i).1).toNat + _
        rw [eventCount] at lo
        rw [eventCount]
        omega
      unfold c
      rw [sums,pow_add]
      cases P.event r.1 <;> rfl
    refine ⟨_,.move label path,max x n,y,?_,process_mono w paid (le_max_right _ _)⟩
    exact (transfer_iff ..).mpr ⟨le_max_left _ _,
      (encoded_move r.2 _ _ _ (P.safe _ _ _ _ label) (power_unrelated k _) y).mpr
        ⟨rfl,a,splitC,rfl⟩⟩

theorem event_complete (P : Program Q k) (h : EventAt P m) :
    ∃ n, LengthLevel (programWords P) (2^eventCount P m) n := by
  obtain ⟨w,path,n,pay⟩ := path_complete P h 0 (Nat.zero_le m)
  refine ⟨n,w,⟨Nat.pow_pos (by decide),power_unrelated _ _,path⟩,?_⟩
  rw [show regCode (computation P 0).2 = 1 from code_zero,Nat.mul_one] at pay
  simpa only [eventCount,Nat.sub_zero] using pay

end Parity
