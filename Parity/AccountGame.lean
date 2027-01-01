module
public import Parity.ReportGame

@[expose] public section
namespace Parity
variable {S Q O R : Type} {d k n : ℕ}
set_option maxHeartbeats 1200000

abbrev AccountOffer (O R : Type) (k : ℕ) := O × (R → ChargeBits k)

def accountAut (u : Bool) (A : Mixed S Q O R k d) :
    TreeAut S (Q × ChargeBits k × Bool) (AccountOffer O R k) R k (d+1+u.toNat) :=
  ⟨(A.start,(fun _ => true),false),fun a x o r =>
    let e := A.next a x.1 o.1 r
    let l := e.2.2.2
    (e.1,(e.2.1,keepCharge x.2.1 (o.2 r) l,x.2.2 || flagReport u x.2.1 l),
      price u x.2.2 e.2.2.1,chargeCode x.2.1 (o.2 r) l)⟩

def forgetMarks (g : Runner (AccountOffer O R k) R) : Runner O R := fun l => (g l).1

def liveAt (A : Mixed S Q O R k d) (t : Tree S) (g : Runner (AccountOffer O R k) R) :
    List R → ChargeBits k
  | [] => fun _ => true
  | r :: h => keepCharge (liveAt A t g h) ((g h).2 r) (instructions A t (forgetMarks g) h r)

def seenFlag (u : Bool) (A : Mixed S Q O R k d) (t : Tree S) (g : Runner (AccountOffer O R k) R) :
    List R → Bool
  | [] => false
  | r :: h => seenFlag u A t g h ||
    flagReport u (liveAt A t g h) (instructions A t (forgetMarks g) h r)

theorem account_location (u : Bool) (A : Mixed S Q O R k d) (t : Tree S)
    (g : Runner (AccountOffer O R k) R) (h : List R) :
    location (accountAut u A) t g h =
      ((location (mixedPlain A) t (forgetMarks g) h).1,
       (location (mixedPlain A) t (forgetMarks g) h).2,liveAt A t g h,seenFlag u A t g h) := by
  induction h with
  | nil => rfl
  | cons r h ih => rw [location,location,ih]; rfl

theorem account_step (u : Bool) (A : Mixed S Q O R k d) (t : Tree S)
    (g : Runner (AccountOffer O R k) R) (h : List R) (r : R) :
    total (accountAut u A) t g (r::h) =
      vector (chargeCode (liveAt A t g h) ((g h).2 r) (instructions A t (forgetMarks g) h r))
        (total (accountAut u A) t g h) := by
  rw [total,edge,account_location]
  rfl

theorem account_win (u : Bool) (A : Mixed S Q O R k d) (t : Tree S)
    (g : Runner (AccountOffer O R k) R) :
    Accept (accountAut u A) t g ↔ ∀ r : ℕ → R,
      reward u (playColors A t (forgetMarks g) r) (seenFlag u A t g ∘ past r) := by
  apply forall_congr'
  intro r
  have eq : ∀ i, (edge (accountAut u A) t g (past r i) (r i)).2.2.1 =
      price u ((seenFlag u A t g ∘ past r) i) (playColors A t (forgetMarks g) r i) := by
    intro i
    rw [edge,account_location]; rfl
  simp only [reward,eq]

theorem hit_stays (u : Bool) (A : Mixed S Q O R k d) (t : Tree S)
    (s : Runner O R) (n : ℕ) (r : ℕ → R) (i : ℕ) :
    (seenHit u A t s n ∘ past r) i = true → (seenHit u A t s n ∘ past r) (i+1) = true := by
  intro h
  simp only [Function.comp_apply] at h ⊢
  rw [past,seenHit,h]; rfl

theorem flag_stays (u : Bool) (A : Mixed S Q O R k d) (t : Tree S)
    (g : Runner (AccountOffer O R k) R) (r : ℕ → R) (i : ℕ) :
    (seenFlag u A t g ∘ past r) i = true → (seenFlag u A t g ∘ past r) (i+1) = true := by
  intro h
  simp only [Function.comp_apply] at h ⊢
  rw [past,seenFlag,h]; rfl

end Parity
