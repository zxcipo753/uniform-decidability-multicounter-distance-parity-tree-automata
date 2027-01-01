module
public import Parity.RelativeBounds

@[expose] public section
namespace Parity
variable {k d n : ℕ} {S Q O R : Type}

-- A left summand is an update. A right summand reports without changing the value.
abbrev Command (k : ℕ) := Action k ⊕ Fin k

def execute (b : Fin k → Bool) (n : ℕ) (v : Values k) : List (Command k) → Option (Values k)
  | [] => some v
  | .inl u :: xs => execute b n (act u v) xs
  | .inr i :: xs => if decide (v i ≤ n) = b i then execute b n v xs else none

def clipped (b : Fin k → Bool) (n : ℕ) (v : BVec k (n+1)) :
    List (Command k) → Option (BVec k (n+1))
  | [] => some v
  | .inl u :: xs => clipped b n (pack (n+1) (act u (unpack v))) xs
  | .inr i :: xs => if decide (unpack v i ≤ n) = b i then clipped b n v xs else none

theorem clamp_act (u : Action k) (v : Values k) :
    pack n (act u (unpack (pack n v))) = pack n (act u v) := by
  funext i
  apply Fin.ext
  cases u <;> simp only [act,pack,unpack] <;> (try split_ifs) <;> omega

theorem clip_exact (b : Fin k → Bool) (n : ℕ) (v : Values k) (xs : List (Command k)) :
    clipped b n (pack (n+1) v) xs = (execute b n v xs).map (pack (n+1)) := by
  induction xs generalizing v with
  | nil => rfl
  | cons u xs ih =>
    cases u with
    | inl a => rw [clipped,execute,clamp_act,ih]
    | inr i =>
      have e : (unpack (pack (n+1) v) i ≤ n) = (v i ≤ n) := by
        apply propext
        simp only [unpack,pack]
        omega
      rw [clipped,execute]
      simp only [e,ih]; split <;> rfl

structure Mixed (S Q O R : Type) (k d : ℕ) where
  start : Q
  upper : Fin k → Bool
  next : S → Q → O → R → Bool × Q × Fin (d+1) × List (Command k)

def mixedPlain (A : Mixed S Q O R k d) : TreeAut S Q O R 0 d :=
  ⟨A.start,fun a q o r =>
    let e := A.next a q o r
    (e.1,e.2.1,e.2.2.1,Fin.elim0)⟩

def instructions (A : Mixed S Q O R k d) (t : Tree S) (s : Runner O R) (h : List R) (r : R) :=
  let x := location (mixedPlain A) t s h
  (A.next (t x.1) x.2 (s h) r).2.2.2

def amounts (A : Mixed S Q O R k d) (t : Tree S) (s : Runner O R) (n : ℕ) :
    List R → Option (Values k) :=
  List.rec (some 0) fun r h rec =>
    rec.bind fun v => execute A.upper n v (instructions A t s h r)

theorem amounts_nil (A : Mixed S Q O R k d) (t : Tree S) (s : Runner O R) (n : ℕ) :
    amounts A t s n [] = some 0 := rfl

theorem amounts_cons (A : Mixed S Q O R k d) (t : Tree S) (s : Runner O R) (n : ℕ)
    (r : R) (h : List R) :
    amounts A t s n (r :: h) =
      (amounts A t s n h).bind fun v => execute A.upper n v (instructions A t s h r) := rfl

def mixedLevel (A : Mixed S Q O R k d) (t : Tree S) (n : ℕ) :=
  ∃ s, Accept (mixedPlain A) t s ∧ ∀ h, amounts A t s n h ≠ none

def saturate (A : Mixed S Q O R k d) (n : ℕ) :
    TreeAut S (Q × Option (BVec k (n+1))) O R 0 (d+1) :=
  ⟨(A.start,some (pack (n+1) 0)),fun a x o r =>
    let e := A.next a x.1 o r
    (e.1,(e.2.1,x.2.bind fun v => clipped A.upper n v e.2.2.2),
      if x.2.isSome then e.2.2.1.castSucc else ⟨1,by omega⟩,Fin.elim0)⟩

theorem saturation_history (A : Mixed S Q O R k d) (t : Tree S) (s : Runner O R)
    (n : ℕ) (h : List R) :
    location (saturate A n) t s h =
      ((location (mixedPlain A) t s h).1,(location (mixedPlain A) t s h).2,
        (amounts A t s n h).map (pack (n+1))) := by
  induction h with
  | nil => rfl
  | cons r h ih =>
    rw [location,location,ih,amounts_cons]
    cases amounts A t s n h with
    | none => rfl
    | some v =>
      simp only [saturate,Option.map_some,Option.bind_some,instructions,clip_exact]
      rfl

theorem saturation_priority (A : Mixed S Q O R k d) (t : Tree S) (s : Runner O R)
    (n : ℕ) (h : List R) (r : R) :
    (edge (saturate A n) t s h r).2.2.1.val =
      if (amounts A t s n h).isSome then (edge (mixedPlain A) t s h r).2.2.1.val else 1 := by
  unfold edge
  rw [saturation_history]
  cases amounts A t s n h <;> rfl

theorem saturation_exact [Nonempty R] (A : Mixed S Q O R k d) (t : Tree S) (n m : ℕ) :
    D (saturate A n) t m ↔ mixedLevel A t n := by
  have same : ∀ s, (∀ h, amounts A t s n h ≠ none) →
      (Accept (saturate A n) t s ↔ Accept (mixedPlain A) t s) := by
    intro s ok
    have good : ∀ h, (amounts A t s n h).isSome = true := by
      intro h
      specialize ok h
      exact Option.isSome_iff_ne_none.mpr ok
    simp only [Accept,saturation_priority,good,↓reduceIte]
  constructor
  · rintro ⟨s,win,_⟩
    have ok : ∀ h, amounts A t s n h ≠ none := by
      intro h fail
      obtain ⟨r,j,eq⟩ := past_rep h
      have lost : ∀ i ≥ j, amounts A t s n (past r i) = none := by
        intro i hi
        induction i, hi using Nat.le_induction with
        | base => rw [eq,fail]
        | succ i _ ih => rw [past,amounts_cons,ih]; rfl
      have tail : ∀ i ≥ j, (edge (saturate A n) t s (past r i) (r i)).2.2.1.val = 1 := by
        intro i hi
        rw [saturation_priority,lost i hi]; rfl
      obtain ⟨p,even,hp⟩ := win r
      have := peak_unique hp (k := 1) ⟨⟨j,fun i hi => (tail i hi).le⟩,
        fun l => ⟨max j l,le_max_right _ _,tail _ (le_max_left _ _)⟩⟩
      omega
    exact ⟨s,(same s ok).mp win,ok⟩
  rintro ⟨s,win,ok⟩
  exact ⟨s,(same s ok).mpr win,fun _ i => Fin.elim0 i⟩

end Parity
