module
public import Parity.DualLevels
public import Parity.ChargeStep

@[expose] public section
namespace Parity
variable {S Q O R : Type} {d k n : ℕ}
set_option maxHeartbeats 1000000

def price (u : Bool) (a : Bool) (p : Fin (d+1)) : Fin (d+1+u.toNat+1) :=
  ⟨(if a then 1 else p.val) + u.toNat,by have := p.isLt; split <;> omega⟩

def unitSign (u : Bool) (A : Mixed S Q O R k d) : Mixed S Q O R k d :=
  {A with upper := fun _ => !u}

def changePlayers (A : Mixed S Q O R k d) : Mixed S Q (O → R) O k d :=
  ⟨A.start,fun _ => false,fun s q f o => A.next s q o (f o)⟩

def signedTest (u : Bool) (A : Mixed S Q O R k d) (n : ℕ) :
    TreeAut S (Q × Option (BVec k (n+1))) O R 0 (d+1+u.toNat) :=
  ⟨(A.start,some (pack (n+1) 0)),fun a x o r =>
    let e := A.next a x.1 o r
    (e.1,(e.2.1,x.2.bind fun v => clipped (fun _ => !u) n v e.2.2.2),
      price u x.2.isNone e.2.2.1,Fin.elim0)⟩

theorem signed_upper (A : Mixed S Q O R k d) (n : ℕ) :
    signedTest false A n = saturate (unitSign false A) n := by
  unfold signedTest saturate
  congr 1
  funext a x o r
  rcases x with ⟨q,_|w⟩ <;> rfl

theorem signed_lower (A : Mixed S Q O R k d) (n : ℕ) :
    signedTest true (changePlayers A) n = flipAut (saturate (unitSign true A) n) := by
  unfold signedTest flipAut
  congr 1
  funext a x f o
  rcases x with ⟨q,_|w⟩ <;> rfl

def runningValue (A : Mixed S Q O R k d) (t : Tree S) (s : Runner O R) : List R → Values k
  | [] => 0
  | r :: h => finishValues (runningValue A t s h) (instructions A t s h r)

def seenHit (u : Bool) (A : Mixed S Q O R k d) (t : Tree S) (s : Runner O R) (n : ℕ) :
    List R → Bool
  | [] => false
  | r :: h => seenHit u A t s n h ||
    hitReport u n (runningValue A t s h) (instructions A t s h r)

def reward (u : Bool) (p : ℕ → Fin (d+1)) (e : ℕ → Bool) :=
  Wins (fun i => (price u (e i) (p i)).val)

theorem after_hit (u : Bool) (p : ℕ → Fin (d+1)) (e : ℕ → Bool)
    (step : ∀ i, e i = true → e (i+1) = true) (a : ℕ) (ha : e a = true) :
    reward u p e ↔ u = true := by
  have tail : ∀ i ≥ a, (price u (e i) (p i)).val = 1 + u.toNat := by
    intro i l
    have hi : e i = true := by
      induction i,l using Nat.le_induction with
      | base => exact ha
      | succ i _ ih => exact step i ih
    simp [hi,price]
  have peak : Peak (fun i => (price u (e i) (p i)).val) (1+u.toNat) :=
    ⟨⟨a,fun i l => (tail i l).le⟩,fun l =>
      ⟨max a l,le_max_right _ _,tail _ (le_max_left _ _)⟩⟩
  constructor
  · rintro ⟨j,ev,h⟩
    have := peak_unique h peak
    cases u <;> simp_all
  rintro rfl
  exact ⟨_,rfl,peak⟩

theorem reward_mono (u : Bool) (p : ℕ → Fin (d+1)) (a b : ℕ → Bool)
    (sa : ∀ i, a i = true → a (i+1) = true)
    (sb : ∀ i, b i = true → b (i+1) = true)
    (ab : ∀ i, favors u (a i) (b i)) (win : reward u p a) : reward u p b := by
  by_cases x : ∃ i, a i = true
  · obtain ⟨i,hi⟩ := x
    have hu := (after_hit u p a sa i hi).mp win
    subst u
    exact (after_hit true p b sb i (ab i hi)).mpr rfl
  by_cases y : ∃ i, b i = true
  · obtain ⟨i,hi⟩ := y
    apply (after_hit u p b sb i hi).mpr
    cases u
    · exact (x ⟨i,ab i hi⟩).elim
    rfl
  have eq : a = b := by
    funext i
    have ha : a i ≠ true := fun h => x ⟨i,h⟩
    have hb : b i ≠ true := fun h => y ⟨i,h⟩
    exact (Bool.eq_false_iff.mpr ha).trans (Bool.eq_false_iff.mpr hb).symm
  exact eq ▸ win

def playColors (A : Mixed S Q O R k d) (t : Tree S) (s : Runner O R) (r : ℕ → R) (i : ℕ) :=
  (edge (mixedPlain A) t s (past r i) (r i)).2.2.1

theorem signed_history (u : Bool) (A : Mixed S Q O R k d) (n : ℕ) (t : Tree S)
    (s : Runner O R) (h : List R) :
    location (signedTest u A n) t s h =
    ((location (mixedPlain A) t s h).1,(location (mixedPlain A) t s h).2,
      if seenHit u A t s n h then none else some (pack (n+1) (runningValue A t s h))) := by
  induction h with
  | nil => rfl
  | cons r h ih =>
    rw [location,location,ih,seenHit,runningValue]
    cases seenHit u A t s n h
    · simp only [signedTest,Bool.false_eq_true,↓reduceIte,Option.bind_some,Bool.false_or,
        clip_exact,hit_exact, instructions]
      split <;> rfl
    rfl

theorem signed_game (u : Bool) (A : Mixed S Q O R k d) (n : ℕ) (t : Tree S) :
    D (signedTest u A n) t 0 ↔
    ∃ s, ∀ r : ℕ → R, reward u (playColors A t s r) (seenHit u A t s n ∘ past r) := by
  have eq : ∀ s, Accept (signedTest u A n) t s ↔
      ∀ r : ℕ → R, reward u (playColors A t s r) (seenHit u A t s n ∘ past r) := by
    intro s
    apply forall_congr'
    intro r
    unfold reward
    have same : ∀ i, (edge (signedTest u A n) t s (past r i) (r i)).2.2.1 =
        price u ((seenHit u A t s n ∘ past r) i) (playColors A t s r i) := by
      intro i
      rw [edge,signed_history,Function.comp_apply]
      cases seenHit u A t s n (past r i) <;> rfl
    simp only [same]
  exact exists_congr fun s => ⟨fun z => (eq s).mp z.1,fun h =>
    ⟨(eq s).mpr h,fun _ i => Fin.elim0 i⟩⟩

end Parity
