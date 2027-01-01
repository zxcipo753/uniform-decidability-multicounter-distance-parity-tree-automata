module
public import Parity.AccountGame

@[expose] public section
namespace Parity
set_option maxHeartbeats 1300000
variable {S Q O R : Type} {d k n m : ℕ}

def countMarks (A : Mixed S Q O R k d) (t : Tree S) (s : Runner O R) (n : ℕ) :
    Runner (AccountOffer O R k) R :=
  fun h => (s h,fun r => belowTrue n (runningValue A t s (r::h)))

theorem mark_on (u : Bool) (A : Mixed S Q O R k d) (t : Tree S) (n : ℕ) :
    D (signedTest u A n) t 0 → D (accountAut u A) t n := by
  rw [signed_game]
  rintro ⟨s,good⟩
  let g := countMarks A t s n
  let b := liveAt A t g
  let v := runningValue A t s
  let w := total (accountAut u A) t g
  have inv : ∀ h, (∀ i, v h i ≤ n → b h i = true) ∧ (∀ i, w h i ≤ v h i) ∧
      (∀ i, w h i ≤ n) ∧ favors u (seenHit u A t s n h) (seenFlag u A t g h) := by
    intro h
    induction h with
    | nil => exact ⟨fun _ _ => rfl,fun _ => le_rfl,fun _ => Nat.zero_le _,by cases u <;> exact id⟩
    | cons r h ih =>
      have data := charge_forward (v h) (w h) (b h) (instructions A t s h r) ih.1 ih.2.1
      unfold w
      rw [account_step,seenHit,seenFlag]
      exact ⟨data.1,data.2.1,data.2.2,favors_or ih.2.2.2
        (report_forward u (v h) (b h) (instructions A t s h r) ih.1).1⟩
  refine ⟨g,(account_win u A t g).mpr ?_,fun h => (inv h).2.2.1⟩
  intro r
  exact reward_mono u (playColors A t s r) _ _ (hit_stays u A t s n r)
    (flag_stays u A t g r) (fun i => (inv (past r i)).2.2.2) (good r)

variable [Fintype S] [Fintype Q] [Fintype O] [Fintype R]

def listLimit (A : Mixed S Q O R k d) :=
  Finset.univ.sup fun x : S × Q × O × R => (A.next x.1 x.2.1 x.2.2.1 x.2.2.2).2.2.2.length

def reportCap (A : Mixed S Q O R k d) (n : ℕ) :=
  n * listLimit A + listLimit A + listLimit A

theorem unmark (u : Bool) (A : Mixed S Q O R k d) (t : Tree S) (n : ℕ) :
    D (accountAut u A) t n → D (signedTest u A (reportCap A n)) t 0 := by
  rw [signed_game]
  rintro ⟨g,win,bd⟩
  let s := forgetMarks g
  let b := liveAt A t g
  let v := runningValue A t s
  let w := total (accountAut u A) t g
  let K := listLimit A
  have inv : ∀ h, (∀ i, b h i = true → v h i ≤ w h i * K + K) ∧
      favors u (seenFlag u A t g h) (seenHit u A t s (reportCap A n) h) := by
    intro h
    induction h with
    | nil => exact ⟨fun _ _ => Nat.zero_le _,by cases u <;> exact id⟩
    | cons r h ih =>
      let l := instructions A t s h r
      let x := location (mixedPlain A) t s h
      have len : l.length ≤ K := Finset.le_sup
        (f := fun y : S × Q × O × R => (A.next y.1 y.2.1 y.2.2.1 y.2.2.2).2.2.2.length)
        (Finset.mem_univ (t x.1,x.2,s h,r))
      have capEq : reportCap A n = n * K + K + K := rfl
      unfold w
      rw [account_step,seenHit,seenFlag]
      refine ⟨charge_backward (v h) (w h) (b h) ((g h).2 r) l len ih.1,
        favors_or ih.2 (report_backward u (v h) (b h) l (by omega) ?_)⟩
      intro i active
      have le : w h i * K ≤ n * K := Nat.mul_le_mul_right K (bd h i)
      have := ih.1 i active
      omega
  refine ⟨s,fun r => ?_⟩
  exact reward_mono u (playColors A t s r) _ _ (flag_stays u A t g r)
    (hit_stays u A t s (reportCap A n) r) (fun i => (inv (past r i)).2)
    ((account_win u A t g).mp win r)

end Parity
