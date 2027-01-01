module
public import Parity.PrimitiveTables

@[expose] public section
namespace Parity
open Encodable
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 32768

abbrev LetterOp (k : ℕ) := Option (Fin k × Bool) ⊕ Fin k
abbrev Address := ℕ × ℕ × ℕ × ℕ
abbrev Entry (k : ℕ) := Bool × ℕ × ℕ × List (LetterOp k)
abbrev RawTable (k : ℕ) := Address × ℕ × ℕ × (Fin k → Bool) × List (Address × Entry k)

variable {k : ℕ}

def instructionOf : LetterOp k → Command k
  | .inl none => .inl .idle
  | .inl (some (i,true)) => .inl (.add i)
  | .inl (some (i,false)) => .inl (.reset i)
  | .inr i => .inr i

def letterOf : Command k → LetterOp k
  | .inl .idle => .inl none
  | .inl (.add i) => .inl (some (i,true))
  | .inl (.reset i) => .inl (some (i,false))
  | .inr i => .inr i

theorem instruction_roundtrip (xs : List (Command k)) :
    (xs.map letterOf).map instructionOf = xs := by
  induction xs with
  | nil => rfl
  | cons a s ih =>
    rw [List.map_cons,List.map_cons,ih]
    rcases a with (_|_|_)|_ <;> rfl

def parseCode {T : Type} [Primcodable T] (d : T) (n : ℕ) : T :=
  (Encodable.decode n).getD d
theorem parse_prim {T : Type} [Primcodable T] (d : T) : Primrec (parseCode d) :=
  Primrec.option_getD.comp .decode (.const d)
def readTable (k : ℕ) : ℕ → RawTable k := parseCode ((0,0,0,0),0,0,fun _ => false,[])

def lookupCode {T U : Type} [DecidableEq T] (d : U) (l : List (T × U)) (x : T) :=
  (l.lookup x).getD d

theorem lookup_prim {T U : Type} [Primcodable T] [Primcodable U] [DecidableEq T] (d : U) :
    Primrec₂ (lookupCode (T := T) d) :=
  Primrec.option_getD.comp (Primrec.listLookup.comp .snd .fst) (.const d)

def fetch (a : RawTable k) (u : Address) : Entry k :=
  lookupCode (false,0,0,[]) a.2.2.2.2 u

def confine (d v : ℕ) : Fin (d+1) := ⟨min d v,Nat.lt_succ_of_le (Nat.min_le_left d v)⟩

abbrev Alpha (a : RawTable k) := Fin a.1.1
abbrev TabState (a : RawTable k) := Fin (a.1.2.1+1)
abbrev Offer (a : RawTable k) := Fin a.1.2.2.1
abbrev Reply (a : RawTable k) := Fin (a.1.2.2.2+1)

def interpretTable (a : RawTable k) : Mixed (Alpha a) (TabState a) (Offer a) (Reply a) k a.2.1 :=
  ⟨confine a.1.2.1 a.2.2.1,a.2.2.2.1,fun s q o r =>
    let e := fetch a (s.val,q.val,o.val,r.val)
    (e.1,confine a.1.2.1 e.2.1,confine a.2.1 e.2.2.1,e.2.2.2.map instructionOf)⟩

theorem read_prim (k : ℕ) : Primrec (readTable k) :=
  parse_prim _

theorem fetch_prim (k : ℕ) : Primrec₂ (fetch (k := k)) :=
  (lookup_prim (false,0,0,[])).comp
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp .fst)))) .snd

def unitClip (a : Fin k → Bool) (n : ℕ) (w : Option (Values k)) (x : LetterOp k) :=
  w.bind fun v => match instructionOf x with
    | .inl u => some (unpack (pack (n+1) (act u v)))
    | .inr j => if decide (v j ≤ n) = a j then some v else none

theorem unit_prim (k : ℕ) :
    Primrec (fun x : ((Fin k → Bool) × ℕ) × Option (Values k) × LetterOp k =>
      unitClip x.1.1 x.1.2 x.2.1 x.2.2) := by
  have each (u : LetterOp k) :
      Primrec (fun x : ((Fin k → Bool) × ℕ) × Option (Values k) × LetterOp k =>
        unitClip x.1.1 x.1.2 x.2.1 u) := by
    unfold unitClip
    refine Primrec.option_bind (Primrec.fst.comp .snd) ?_
    cases h : instructionOf u with
    | inr j =>
      apply Primrec.ite
      · exact (Primrec.eq.comp
          ((Primrec.nat_le.comp (Primrec.fin_app.comp .snd (.const j))
            (Primrec.snd.comp (Primrec.fst.comp .fst))).decide)
          (Primrec.fin_app.comp (Primrec.fst.comp (Primrec.fst.comp .fst)) (.const j)))
      · exact Primrec.option_some.comp .snd
      · exact Primrec.const _
    | inl op =>
      apply Primrec.option_some.comp
      apply Primrec.fin_curry.mpr
      have av : Primrec (fun x : (((((Fin k → Bool) × ℕ) × Option (Values k) × LetterOp k) ×
          Values k) × Fin k) => act op x.1.2 x.2) := by
        cases op with
        | idle => exact Primrec.fin_app.comp (Primrec.snd.comp .fst) .snd
        | add j =>
          exact Primrec.ite (Primrec.eq.comp .snd (.const j))
            (Primrec.succ.comp (Primrec.fin_app.comp (Primrec.snd.comp .fst) (.const j)))
            (Primrec.fin_app.comp (Primrec.snd.comp .fst) .snd)
        | reset j =>
          exact Primrec.ite (Primrec.eq.comp .snd (.const j))
            (.const 0) (Primrec.fin_app.comp (Primrec.snd.comp .fst) .snd)
      exact Primrec.nat_min.comp (Primrec.succ.comp (Primrec.snd.comp
        (Primrec.fst.comp (Primrec.fst.comp .fst)))) av
  let s := (Finset.univ : Finset (LetterOp k)).toList
  have aux (l : List (LetterOp k)) :
      Primrec (fun x : ((Fin k → Bool) × ℕ) × Option (Values k) × LetterOp k =>
        if x.2.2 ∈ l then unitClip x.1.1 x.1.2 x.2.1 x.2.2 else none) := by
    induction l with
    | nil => simpa using (Primrec.const (α := ((Fin k → Bool) × ℕ) × Option (Values k) ×
        LetterOp k) (none : Option (Values k)))
    | cons a l ih =>
      apply (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp .snd) (.const a)) (each a) ih).of_eq
      intro x
      by_cases e : x.2.2 = a <;> simp [e]
  simpa [s] using aux s

def foldClip (p : (Fin k → Bool) × ℕ) (v : Option (Values k)) (l : List (LetterOp k)) :=
  l.foldl (unitClip p.1 p.2) v

theorem fold_prim (k : ℕ) :
    Primrec (fun x : ((Fin k → Bool) × ℕ) × Option (Values k) × List (LetterOp k) =>
      foldClip x.1 x.2.1 x.2.2) :=
  Primrec.list_foldl (h := fun (x : ((Fin k → Bool) × ℕ) × Option (Values k) × List (LetterOp k)) (y : Option (Values k) × LetterOp k) => unitClip x.1.1 x.1.2 y.1 y.2)
    (Primrec.snd.comp .snd) (Primrec.fst.comp .snd)
    ((unit_prim k).comp ((Primrec.fst.comp .fst).pair .snd))

theorem fold_exact (a : Fin k → Bool) (n : ℕ) (v : Option (BVec k (n+1)))
    (l : List (LetterOp k)) :
    foldClip (a,n) (v.map unpack) l =
      (v.bind (fun w => clipped a n w (l.map instructionOf))).map unpack := by
  induction l generalizing v with
  | nil => cases v <;> rfl
  | cons x l ih =>
    cases v with
    | none => exact ih none
    | some v =>
      simp only [foldClip,List.foldl_cons,Option.map_some,List.map_cons,Option.bind_some,
        unitClip]
      cases instructionOf x with
      | inl u => exact ih (some (pack (n+1) (act u (unpack v))))
      | inr j =>
        simp only [clipped]
        split_ifs
        · exact ih (some v)
        · exact ih none

end Parity
