module
public import Parity.Announcement

@[expose] public section
namespace Parity

variable {S Q O R I : Type} {k d n : ℕ}
  {A : TreeAut S Q O R k d} {B : Builder S Q O R I} {i₀ : I}

-- The state stored along a forced chain can include its ordinary control
-- type, in addition to the local copy. Only the empty tick subset is used.
structure ChainTable (Q O R I : Type) (k : ℕ) where
  reply : List Bool → Q → I → O → R × I
  unary : List Bool → Q → O → R → Fin k → I → I

def through (F : ChainTable Q O R I k) (h : List Bool) (q : Q) (o : O) (r : R) (i : I) :=
  (List.finRange k).foldl (fun j a => F.unary h q o r a j) i

def collapse (t : Tree S) (F : ChainTable Q O R I k) : Builder S Q O R I :=
  fun h => (t h, fun q i o =>
    let z := F.reply h q i o
    (z.1,through F h q o z.1 z.2))

def physical (u : ℕ → Fin k → Fin 3) : ℕ → List (Step k)
  | 0 => []
  | j+1 => physical u j ++ ([],Action.idle) :: chain (u j) (fun _ => []) (List.finRange k)

theorem physical_quiet (u : ℕ → Fin k → Fin 3) (j : ℕ) : Quiet (physical u j) := by
  induction j with
  | zero => simp [physical,Quiet]
  | succ j ih =>
    intro m h
    rw [physical] at h
    rcases List.mem_append.mp h with old|new
    · exact ih _ old
    rcases List.mem_cons.mp new with e|e
    · subst m; rfl
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp e
    rfl

theorem physical_safe {v : ℕ → Values k} {u : ℕ → Fin k → Fin 3}
    (init : v 0 = 0) (steps : ∀ j, v (j+1) = vector (u j) (v j))
    (bound : ∀ j a, v j a ≤ n) (j : ℕ) :
    safe n 0 (physical u j) ∧ runList 0 (physical u j) = v j := by
  induction j with
  | zero => exact ⟨fun _ => Nat.zero_le _,init.symm⟩
  | succ j ih =>
    rw [physical]
    constructor
    · apply safe_join ih.1
      rw [ih.2]
      exact ⟨bound j,chain_safe _ _ _ _ (List.nodup_finRange _) (bound j)
        (fun a _ => by rw [act,← steps]; exact bound _ _)⟩
    · rw [run_join,ih.2,runList,act,steps]
      funext a
      rw [chain_vector _ _ _ _ (List.nodup_finRange _)]
      simp

def ChainDefense (A : TreeAut S Q O R k d) (t : Tree S) (F : ChainTable Q O R I k)
    (i₀ : I) (n : ℕ) :=
  ∀ (δ : ℕ → Bool) (q : ℕ → Q) (i : ℕ → I) (o : ℕ → O),
    let r := fun j => F.reply (past δ j) (q j) (i j) (o j)
    let move := fun j => A.next (t (past δ j)) (q j) (o j) (r j).1
    q 0 = A.start → i 0 = i₀ →
    (∀ j, δ j = (move j).1 ∧ q (j+1) = (move j).2.1 ∧
      i (j+1) = through F (past δ j) (q j) (o j) (r j).1 (r j).2) →
    (∀ j, Legal n (initialOrder k) 0 (physical (fun l => (move l).2.2.2) j)) →
    ¬ Wins (padded k (fun j => (move j).2.2.1.val))

theorem collapse_defense {F : ChainTable Q O R I k} {t : Tree S}
    (defend : ChainDefense A t F i₀ n) : Refutes A i₀ n (collapse t F) := by
  rintro δ ⟨q,i,o,v,start,entry,zero,steps,even⟩
  apply defend δ q i o start entry (fun j =>
    ⟨(steps j).1,(steps j).2.1,(steps j).2.2.1⟩) _ ((padded_wins k).mpr even)
  intro j
  refine quiet_legal (physical_safe zero ?_ (fun l => (steps l).2.2.2.2) j).1
    (physical_quiet _ j) (fun _ => le_rfl)
  exact fun l => (steps l).2.2.2.1

-- Restricted to the ordinary and unary cells of a simultaneous graph.
theorem compressed {b : ℕ} (extract : ∀ t, ¬ P A t b →
    ∃ F, ChainDefense A t F i₀ n) : Compression A i₀ n ((b+1)^k-1) := by
  intro t fail
  obtain ⟨F,d⟩ := extract t (fun w => fail ((projection A t b).2 w))
  exact ⟨collapse t F,rfl,collapse_defense d⟩

def markCap (V : ℕ) : ℕ → ℕ → ℕ
  | 0, b => b
  | j+1, b => 3*V*(markCap V j b+1)

def responseCap : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, n => n
  | k+1,W,d,n => markCap ((d+1)*W) (d+1) (responseCap k ((d+1)*W) d n)

def copies : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | k+1,W,d =>
    let V := (d+1)*W
    (d+1)*((3*(2^V-1))^(d+1)*(2*copies k V d))

def H (k W d n : ℕ) := if k = 0 then n else cap k (responseCap k W d n)

theorem mark_ge {V : ℕ} (pos : 0 < V) (j b : ℕ) : b ≤ markCap V j b := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [markCap]
    exact (ih.trans (Nat.le_succ _)).trans (Nat.le_mul_of_pos_left _ (by omega))

theorem response_ge {W : ℕ} (pos : 0 < W) (k d n : ℕ) : n ≤ responseCap k W d n := by
  induction k generalizing W with
  | zero => exact le_rfl
  | succ k ih =>
    have p := Nat.mul_pos (Nat.succ_pos d) pos
    exact (ih p).trans (mark_ge p _ _)

theorem uniform_bounds {W : ℕ}
    (det : ∀ n, J A i₀ n ∨ ∃ B, Refutes A i₀ n B)
    (positional : k = 0 → ∀ n, Compression A i₀ n n)
    (extract : 0 < k → ∀ n t, ¬ P A t (responseCap k W d n) →
      ∃ F, ChainDefense A t F i₀ n) :
    (∀ n, J A i₀ n → Universal A (H k W d n)) ∧
    ((∃ b, Universal A b) ↔ ∃ n, J A i₀ n) := by
  have c : ∀ n, Compression A i₀ n (H k W d n) := by
    intro n
    unfold H
    split
    · rename_i h; exact positional h n
    · rename_i h; exact compressed (extract (Nat.pos_of_ne_zero h) n)
  have w := fun n => announcement (det n) (c n)
  exact ⟨fun n => (w n).2,fun ⟨n,h⟩ => ⟨n,(w n).1 h⟩,fun ⟨n,h⟩ => ⟨_,(w n).2 h⟩⟩

end Parity
