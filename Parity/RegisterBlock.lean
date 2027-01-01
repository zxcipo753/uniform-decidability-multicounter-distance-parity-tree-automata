module
public import Parity.TrialSearch
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Option

@[expose] public section
namespace Parity
set_option maxHeartbeats 1600000

abbrev OpRow (k : ℕ) := Fin k → Fin 3

structure RegBlock (k : ℕ) where
  Ctrl : Type
  finite : Fintype Ctrl
  entry : Ctrl
  run : Ctrl → (Fin k → Bool) → Option Ctrl × OpRow k

variable {k : ℕ}

def emptyBits (v : Values k) (r : Fin k) := decide (v r = 0)
def changeRegs (v : Values k) (u : OpRow k) : Values k :=
  fun r => v r + (if u r = 1 then 1 else 0) - (if u r = 2 then 1 else 0)

theorem idle_regs (v : Values k) : changeRegs v 0 = v := by
  funext r; simp [changeRegs]

inductive BlockRun (G : RegBlock k) : Option G.Ctrl → Values k → Values k → Prop
  | done (v) : BlockRun G none v v
  | more {q v p u w} (e : G.run q (emptyBits v) = (p,u))
      (h : BlockRun G p (changeRegs v u) w) : BlockRun G (some q) v w

def takesBlock (G : RegBlock k) := BlockRun G (some G.entry)

theorem embed_block {A B : RegBlock k} (f : A.Ctrl → B.Ctrl)
    (exit : Option B.Ctrl) (sub : ∀ q z,
      B.run (f q) z = ((A.run q z).1.elim exit (fun p => some (f p)),(A.run q z).2))
    {q v w t} (h : BlockRun A q v w) (g : BlockRun B exit w t) :
    BlockRun B (q.elim exit (fun p => some (f p))) v t := by
  induction h with
  | done => exact g
  | @more q v p u w e _ ih =>
    refine BlockRun.more (q := f q) (u := u) ?_ (ih g)
    rw [sub,e]

def seqBlock (A B : RegBlock k) : RegBlock k :=
  ⟨A.Ctrl ⊕ B.Ctrl,by let := A.finite; let := B.finite; infer_instance,Sum.inl A.entry,fun q z =>
    match q with
    | .inl p => ((A.run p z).1.elim (some (.inr B.entry)) (fun j => some (.inl j)),(A.run p z).2)
    | .inr p => ((B.run p z).1.elim none (fun j => some (.inr j)),(B.run p z).2)⟩

theorem seq_run {A B : RegBlock k} {v w t} (h : takesBlock A v w) (g : takesBlock B w t) :
    takesBlock (seqBlock A B) v t := by
  have back : BlockRun (seqBlock A B) (some (.inr B.entry)) w t :=
    embed_block (B := seqBlock A B) Sum.inr none (fun _ _ => rfl) g (.done _)
  exact embed_block (B := seqBlock A B) Sum.inl _ (fun _ _ => rfl) h back

def repeatBlock (i : Fin k) (A : RegBlock k) : RegBlock k :=
  ⟨Option A.Ctrl,by let := A.finite; infer_instance,none,fun q z =>
    match q with
    | none => if z i then (none,0) else (some (some A.entry),0)
    | some p => ((A.run p z).1.elim (some none) (fun j => some (some j)),(A.run p z).2)⟩

theorem repeat_done (i : Fin k) (A : RegBlock k) (v : Values k) (h : v i = 0) :
    takesBlock (repeatBlock i A) v v := by
  apply BlockRun.more (p := none) (u := 0)
  · simp [repeatBlock,emptyBits,h]
  rw [idle_regs]
  exact .done _

theorem repeat_again (i : Fin k) {A : RegBlock k} {v w t : Values k}
    (h : v i ≠ 0) (g : takesBlock A v w) (s : takesBlock (repeatBlock i A) w t) :
    takesBlock (repeatBlock i A) v t := by
  apply BlockRun.more (p := some (some A.entry)) (u := 0)
  · simp [repeatBlock,emptyBits,h]
  rw [idle_regs]
  exact embed_block (B := repeatBlock i A) some (some none) (fun _ _ => rfl) g s

def singleBlock (u : OpRow k) : RegBlock k := ⟨Unit,inferInstance,(),fun _ _ => (none,u)⟩

theorem single_run (u : OpRow k) (v : Values k) : takesBlock (singleBlock u) v (changeRegs v u) :=
  BlockRun.more rfl (.done _)

end Parity
