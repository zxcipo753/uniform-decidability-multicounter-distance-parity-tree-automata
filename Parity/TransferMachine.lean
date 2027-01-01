module
public import Parity.PairCommands

@[expose] public section
namespace Parity

-- Each enabled arc has one finite transducer and one successor.
structure TransferGraph (X T Y : Type) where
  entry : X
  terminal : X → Bool
  enabled : X → T → Bool
  target : X → T → X
  machine : X → T → Unary Y

variable {X T Y : Type} {D n i x z : ℕ}

inductive ArcWord (G : TransferGraph X T Y) : X → List (Unary Y) → Prop
  | done {p} : G.terminal p = true → ArcWord G p []
  | cons {p a l} : G.enabled p a = true → ArcWord G (G.target p a) l →
    ArcWord G p (G.machine p a :: l)

def terminalList := closeA ++ upC ++ closeC

theorem terminal_list (n x z : ℕ) :
    execute pairSigns n (pairValues x z) terminalList =
    if x = n ∧ z+1 = n then some (pairValues 0 0) else none := by
  have append : ∀ (v : Values 4) (l r : List (Command 4)),
      execute pairSigns n v (l ++ r) =
        (execute pairSigns n v l).bind fun v' => execute pairSigns n v' r := by
    intro v l r
    induction l generalizing v with
    | nil => rfl
    | cons a l ih =>
      cases a with
      | inl a => exact ih _
      | inr j =>
        rw [List.cons_append,execute,execute]; split <;> first | rfl | exact ih _
  rw [terminalList,List.append_assoc,append,finish_a]
  by_cases e : x = n <;> simp [e,raise_c,finish_c]

abbrev TransferNode (D : ℕ) (X T Y : Type) :=
  (Bool × Fin D) ⊕ (X ⊕ ((X × Option T) ⊕ ((X × T × Y) ⊕ Unit)))

abbrev Token (T : Type) := Bool × Option T

def scanNode (b : Bool) (r : Fin D) : TransferNode D X T Y := .inl (b,r)
def entryNode (p : X) : TransferNode D X T Y := .inr (.inl p)
def waitNode (p : X) (a : Option T) : TransferNode D X T Y := .inr (.inr (.inl (p,a)))
def pushNode (p : X) (a : T) (y : Y) : TransferNode D X T Y :=
  .inr (.inr (.inr (.inl (p,a,y))))
def deadNode : TransferNode D X T Y := .inr (.inr (.inr (.inr ())))

def permitArc (G : TransferGraph X T Y) (p : X) : Option T → Bool
  | none => G.terminal p
  | some a => G.enabled p a

def transferMachine (G : TransferGraph X T Y) (pos : 0 < D) (test : ℕ → Bool) :
    Spine Bool (TransferNode D X T Y) (Token T) 4 :=
  ⟨scanNode false ⟨0,pos⟩,pairSigns,fun b s o =>
    match s with
    | .inl (seen,r) =>
      if b then (some (if seen && test r.val then entryNode G.entry else deadNode),[])
      else (some (scanNode true ⟨(r.val+1)%D,Nat.mod_lt _ pos⟩),upA)
    | .inr (.inl p) =>
      if permitArc G p o.2 then (some (waitNode p o.2),[]) else (some deadNode,[])
    | .inr (.inr (.inl (p,a))) =>
      if o.1 then (some (waitNode p a),upA ++ upC)
      else
        match a with
        | none => (none,terminalList)
        | some t => (some (pushNode p t (G.machine p t).start),closeA)
    | .inr (.inr (.inr (.inl (p,a,y)))) =>
      let M := G.machine p a
      if o.1 then (some (pushNode p a (M.step y).1),upC ++ outputList (M.step y).2)
      else
        match M.last y with
        | none => (some deadNode,[])
        | some count => (some (entryNode (G.target p a)),outputList count ++ closeC)
    | .inr (.inr (.inr (.inr _))) => (some deadNode,[])⟩

theorem up_a (n x z : ℕ) :
    execute pairSigns n (pairValues x z) upA = some (pairValues (x+1) z) :=
  raise_a n x z []

theorem both_up (n x z : ℕ) :
    execute pairSigns n (pairValues x z) (upA ++ upC) = some (pairValues (x+1) (z+1)) := by
  rw [raise_a]
  exact raise_c _ _ _ []

theorem push_up (n x z a : ℕ) :
    execute pairSigns n (pairValues x z) (upC ++ outputList a) =
      some (pairValues (x+a) (z+1)) := by
  rw [raise_c]
  simpa only [List.append_nil,execute] using raise_many n x (z+1) a []

theorem push_end (n x z a : ℕ) :
    execute pairSigns n (pairValues x z) (outputList a ++ closeC) =
      if z = n then some (pairValues (x+a) 0) else none := by
  rw [raise_many,finish_c]

end Parity
