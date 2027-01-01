module
public import Parity.BranchDual

@[expose] public section
namespace Parity
set_option maxHeartbeats 1600000

abbrev Flags (k : ℕ) := Fin k → Bool
abbrev Tape (k : ℕ) := Tree (Option (Flags k))
abbrev Lens (k : ℕ) := Option (Fin k × Bool)
abbrev Pick (k : ℕ) := Lens k × Bool
abbrev Phase (Q : Type) (k : ℕ) := Option ((Q × Lens k) ⊕ (Bool ⊕ Bool))

variable {Q : Type} {k : ℕ}

def scanning (q : Q) (l : Lens k) : Phase Q k := some (.inl (q,l))
def waiting (b : Bool) : Phase Q k := some (.inr (.inl b))
def resultOf (b : Bool) : Phase Q k := some (.inr (.inr b))

def Opp (k : ℕ) : Bool → Type
  | true => Pick k
  | false => Bool

def respond : (a : Bool) → Pick k → Opp k a → Option (Pick k)
  | true,_,r => some r
  | false,o,r => cond r none (some o)

def mainReply : (a : Bool) → Opp k a
  | true => (none,false)
  | false => false

def pairTest (i : Fin 2) : Bool := decide (i.val = 0)
def twoCounts (x y : ℕ) : Values 2 := fun i => if i = 0 then x else y
def bothUp : List (Command 2) := [.inl (.add 0),.inl (.add 1)]
def testNow (b : Bool) : List (Command 2) :=
  if b then [.inr 0,.inl (.add 1),.inr 1] else [.inr 0,.inr 1]

def counted (l : Lens k) (u : Fin k → Fin 3) : List (Command 2) :=
  match l with
  | none => [.inl (.add 0)]
  | some (j,b) =>
    if u j = 1 then [.inl (.add (if b then 0 else 1))]
    else if u j = 2 then [.inl (.add (if b then 1 else 0))] else []

def seeFlag (a z : Bool) := if a then z else !z

def inspectFlag (a : Bool) (z : Flags k) : Lens k → Bool
  | none => false
  | some (j,b) => b == seeFlag a (z j)

def advanceScan (P : Program Q k) (a : Bool) (q : Q) (l : Lens k) (z : Flags k) :
    Phase Q k × List (Command 2) :=
  match P.next q z with
  | none => (resultOf (if l.isSome then a else !a),[])
  | some (q',u) => (scanning q' l,counted l u)

def scanMove (P : Program Q k) (a tag : Bool) (x : Option (Flags k))
    (sel : Pick k) (delay : Bool) : Phase Q k → Phase Q k × List (Command 2)
  | none =>
    if tag && x.isSome then (resultOf false,[]) else (scanning P.start sel.1,[])
  | some (.inl (q,l)) =>
    match x with
    | none =>
      match l with
      | none => (resultOf (!a || P.event q),[.inr 0])
      | some _ => (resultOf a,[])
    | some z =>
      if sel.2 && inspectFlag a z l then (waiting ((l.map Prod.snd).getD false),[])
      else advanceScan P a q l z
  | some (.inr (.inl b)) =>
    if delay then (waiting b,bothUp) else (resultOf true,testNow b)
  | some (.inr (.inr b)) => (resultOf b,[])

def scanColor (a : Bool) : Phase Q k → Fin 2
  | some (.inr (.inr true)) => 0
  | some (.inl (_,none)) => if a then 1 else 0
  | _ => 1

def scanner (P : Program Q k) (a tag : Bool) :
    StateGame (Option (Flags k)) (Phase Q k) (Pick k × Bool) (Opp k a) 2 :=
  ⟨none,pairTest,scanColor a,fun x q o r =>
    match respond a o.1 r with
    | none => (true,resultOf true,[])
    | some s => (false,scanMove P a tag x s o.2 q)⟩

def oneTree (P : Program Q k) (a tag : Bool) := stated (scanner P a tag)
def scanGame (P : Program Q k) (a tag : Bool) (n : ℕ) := branchesOf (scanner P a tag) n
def canScan (P : Program Q k) (a tag : Bool) (n : ℕ)
    (t : Tape k) (p : Phase Q k) (v : Values 2) :=
  branchWin (scanGame P a tag n) (t,p,v)

theorem result_exact (P : Program Q k) (a tag : Bool) (n : ℕ)
    (t : Tape k) (v : Values 2) (b : Bool) :
    canScan P a tag n t (resultOf b) v ↔ b = true := by
  cases b with
  | true =>
    simp only [iff_true]
    refine  (good_region (scanGame P a tag n)
      (fun x => x.2.1 = resultOf true) ?_ _ rfl)
    rintro ⟨s,p,w⟩ (e : p = _)
    subst p
    refine ⟨rfl,((none,false),false),fun r => ?_⟩
    simp only [scanGame,branchesOf,scanner]
    cases respond a (none,false) r <;> exact ⟨_,rfl,rfl⟩
  | false =>
    let : Nonempty (Opp k a) := ⟨mainReply a⟩
    simp only [Bool.false_eq_true,iff_false]
    refine  (bad_region (scanGame P a tag n)
      (fun x => x.2.1 = resultOf false) ?_ _ rfl)
    rintro ⟨s,p,w⟩ (e : p = _)
    subst p
    refine ⟨rfl,fun o => ⟨mainReply a,fun y h => ?_⟩⟩
    have eq : (scanGame P a tag n).step (s,resultOf false,w) o (mainReply a) =
        some (descend s false,resultOf false,w) := by cases a <;> rfl
    rw [eq] at h
    cases h
    rfl

end Parity
