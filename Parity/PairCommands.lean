module
public import Parity.SpineExact
public import Parity.EventBounds

@[expose] public section
namespace Parity
set_option maxHeartbeats 1000000

def pairSigns (i : Fin 4) := decide (i.val % 2 = 0)
def pairValues (x z : ℕ) : Values 4 := fun i => if i.val < 2 then x else z
def upA : List (Command 4) := [.inl (.add 0),.inl (.add 1)]
def upC : List (Command 4) := [.inl (.add 2),.inl (.add 3)]
def closeA : List (Command 4) :=
  [.inr 0,.inl (.add 1),.inr 1,.inl (.reset 0),.inl (.reset 1)]
def closeC : List (Command 4) :=
  [.inr 2,.inl (.add 3),.inr 3,.inl (.reset 2),.inl (.reset 3)]

def outputList : ℕ → List (Command 4)
  | 0 => []
  | x+1 => upA ++ outputList x

theorem raise_a (n x z : ℕ) (l : List (Command 4)) :
    execute pairSigns n (pairValues x z) (upA ++ l) =
      execute pairSigns n (pairValues (x+1) z) l := by
  have e : act (.add 1) (act (.add 0) (pairValues x z)) = pairValues (x+1) z := by
    funext i
    rcases i with ⟨_|_|_|_|i,h⟩ <;> rfl
  rw [← e]
  rfl

theorem raise_c (n x z : ℕ) (l : List (Command 4)) :
    execute pairSigns n (pairValues x z) (upC ++ l) =
      execute pairSigns n (pairValues x (z+1)) l := by
  have e : act (.add 3) (act (.add 2) (pairValues x z)) = pairValues x (z+1) := by
    funext i
    rcases i with ⟨_|_|_|_|i,h⟩ <;> first | rfl | omega
  rw [← e]
  rfl

theorem raise_many (n x z m : ℕ) (l : List (Command 4)) :
    execute pairSigns n (pairValues x z) (outputList m ++ l) =
      execute pairSigns n (pairValues (x+m) z) l := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [outputList,List.append_assoc,raise_a,ih,show x+1+m=x+(m+1) by omega]

theorem finish_a (n x z : ℕ) :
    execute pairSigns n (pairValues x z) closeA =
      if x = n then some (pairValues 0 z) else none := by
  have e : act (.reset 1) (act (.reset 0) (act (.add 1) (pairValues x z))) =
      pairValues 0 z := by
    funext i
    rcases i with ⟨_|_|_|_|i,h⟩ <;> rfl
  change (if decide (x ≤ n) = true then
     (if decide (x+1 ≤ n) = false then some (act (.reset 1) (act (.reset 0)
       (act (.add 1) (pairValues x z)))) else none) else none) = _
  rw [e]
  simp only [decide_eq_true_eq,decide_eq_false_iff_not]
  split_ifs <;> first | rfl | omega

theorem finish_c (n x z : ℕ) :
    execute pairSigns n (pairValues x z) closeC =
      if z = n then some (pairValues x 0) else none := by
  have e : act (.reset 3) (act (.reset 2) (act (.add 3) (pairValues x z))) =
      pairValues x 0 := by
    funext i
    rcases i with ⟨_|_|_|_|i,h⟩ <;> first | rfl | omega
  change (if decide (z ≤ n) = true then
     (if decide (z+1 ≤ n) = false then some (act (.reset 3) (act (.reset 2)
       (act (.add 3) (pairValues x z)))) else none) else none) = _
  rw [e]
  simp only [decide_eq_true_eq,decide_eq_false_iff_not]
  split_ifs <;> first | rfl | omega

end Parity
