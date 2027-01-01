module
public import Parity.ClassOrder

@[expose] public section
namespace Parity
open scoped Classical

variable {Q C : Type} {r m R i : ℕ} {L : ClassList (Letter Q C r) m}
abbrev Stack (Q C : Type) (r : ℕ) := List (Block (Letter Q C r))

-- Legal choices expose just the new matrix or a decision to retain.
-- R counts the minimum number of equal middle factors for this policy.
def ShortChoice (R : ℕ) (u : List (Letter Q C r)) (z : Letter Q C r) :=
  ∃ x f y, f*f = f ∧ Below f u.prod ∧ Below u.prod f ∧
    Factors x f y u R ∧ z = x * sharp good f * y

def sendNow (L : ClassList (Letter Q C r) m) (R i : ℕ) (u : List (Letter Q C r)) :=
  L.rank u.prod ≠ i ∨ (¬ stableNumber L i ∧ eligible u R)

noncomputable def choiceAt (L : ClassList (Letter Q C r) m) (R i : ℕ)
    (u : List (Letter Q C r)) : Letter Q C r :=
  if h : L.rank u.prod = i ∧ ¬ stableNumber L i ∧ eligible u R then
    Classical.choose (show ∃ z, ShortChoice R u z by
      obtain ⟨x,f,y,ff,lo,hi,a⟩ := h.2.2
      exact ⟨_,x,f,y,ff,lo,hi,a,rfl⟩)
  else u.prod

theorem choice_spec (L : ClassList (Letter Q C r) m) (R i : ℕ)
    (u : List (Letter Q C r)) :
    choiceAt L R i u = u.prod ∧ ¬ (L.rank u.prod = i ∧ ¬ stableNumber L i ∧ eligible u R) ∨
    ShortChoice R u (choiceAt L R i u) ∧ L.rank u.prod = i ∧ ¬ stableNumber L i := by
  unfold choiceAt
  split
  · rename_i h
    exact Or.inr ⟨Classical.choose_spec _,h.1,h.2.1⟩
  exact Or.inl ⟨rfl,by assumption⟩

theorem choice_later [Finite Q] [Finite C] {u : List (Letter Q C r)}
    (rank : i ≤ L.rank u.prod) (send : sendNow L R i u) :
    i < L.rank (choiceAt L R i u) := by
  rcases choice_spec L R i u with ⟨plain,no⟩|⟨⟨x,f,y,ff,a,b,_,eq⟩,hi,unst⟩
  · rw [plain]
    apply lt_of_le_of_ne rank
    intro e
    exact no ⟨e.symm,send.resolve_left (not_not.mpr e.symm)⟩
  have same := ((L.same _ _).mpr ⟨a,b⟩).trans hi
  have drop := later_class ff (mt (stable_number_iff same).mpr unst) x y
  rw [eq,← same]
  exact L.later _ _ drop.1 drop.2

theorem choice_long [Fintype Q] [Fintype C] {n : ℕ} {u : Stack Q C r}
    (long : Fintype.card Q * (n+1)^Fintype.card C + 2 ≤ R) :
    LongOutput n u (choiceAt L R i (summaries u)) := by
  rcases choice_spec L R i (summaries u) with ⟨plain,_⟩|⟨⟨x,f,y,ff,_,_,parts,eq⟩,_⟩
  · exact Or.inl plain
  obtain ⟨a,b,xs,p,h,k,len,g⟩ := parts
  exact Or.inr ⟨x,f,y,ff,eq,a,b,xs,p,h,k,long.trans len,g⟩

theorem choice_emission {u : Stack Q C r} (len : 3 ≤ R) :
    (stableNumber L i → choiceAt L R i (summaries u) = (summaries u).prod) ∧
    Emitted u (choiceAt L R i (summaries u)) := by
  rcases choice_spec L R i (summaries u) with ⟨plain,_⟩|⟨⟨x,f,y,ff,_,_,parts,eq⟩,_,unst⟩
  · exact ⟨fun _ => plain,Or.inl plain⟩
  obtain ⟨a,b,xs,p,h,k,l,g⟩ := parts
  exact ⟨fun st => (unst st).elim,Or.inr ⟨x,f,y,ff,eq,a,b,xs,p,h,k,len.trans l,g⟩⟩

variable {P : Buffers (Letter Q C r)} {a : Letter Q C r}

noncomputable def arrivals (L : ClassList (Letter Q C r) m) (R : ℕ)
    (P : Buffers (Letter Q C r)) (a : Letter Q C r) : ℕ → Block (Letter Q C r)
  | 0 => (a,[a])
  | i+1 =>
    let u := P i ++ [arrivals L R P a i]
    (choiceAt L R i (summaries u),dataOf u)

def inOrder (L : ClassList (Letter Q C r) m) (P : Buffers (Letter Q C r)) :=
  ∀ i, P i ≠ [] → L.rank (summaries (P i)).prod = i ∧ uniformClass (summaries (P i))

noncomputable def fullList (L : ClassList (Letter Q C r) m) (R : ℕ)
    (P : Buffers (Letter Q C r)) (a : Letter Q C r) (i : ℕ) :=
  summaries (P i ++ [arrivals L R P a i])

def stopsAt (L : ClassList (Letter Q C r) m) (R : ℕ)
    (P : Buffers (Letter Q C r)) (a : Letter Q C r) (i : ℕ) :=
  ¬ sendNow L R i (fullList L R P a i)

theorem reached_rank [Finite Q] [Finite C] (i : ℕ)
    (sent : ∀ j < i, ¬ stopsAt L R P a j) : i ≤ L.rank (arrivals L R P a i).1 := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    apply choice_later _ (not_not.mp (sent i (by omega)))
    apply (ih (fun j lt => sent j (by omega))).trans
    apply member_rank
    simp [fullList,summaries]

theorem stop_exists [Finite Q] [Finite C] (L : ClassList (Letter Q C r) m)
    (R : ℕ) (P : Buffers (Letter Q C r)) (a : Letter Q C r) :
    ∃ i, stopsAt L R P a i := by
  by_contra no
  have late := reached_rank (L := L) (R := R) (P := P) (a := a) m
    (fun j _ h => no ⟨j,h⟩)
  exact Nat.not_le_of_gt (L.bound _) late

variable [Finite Q] [Finite C]

noncomputable def stopIndex (L : ClassList (Letter Q C r) m)
    (R : ℕ) (P : Buffers (Letter Q C r)) (a : Letter Q C r) :=
  Nat.find (stop_exists L R P a)

noncomputable def tickQueue (L : ClassList (Letter Q C r) m)
    (R : ℕ) (P : Buffers (Letter Q C r)) (a : Letter Q C r) : Buffers (Letter Q C r) :=
  fun i => if i < stopIndex L R P a then [] else if i = stopIndex L R P a then
    P i ++ [arrivals L R P a i] else P i

theorem cascade_step (L : ClassList (Letter Q C r) m) (R : ℕ)
    (P : Buffers (Letter Q C r)) (a : Letter Q C r) :
    stopIndex L R P a < m ∧
    Cascade P (tickQueue L R P a) (arrivals L R P a) (stopIndex L R P a) := by
  have le := reached_rank (stopIndex L R P a) (L := L) (R := R) (P := P) (a := a)
    (fun _ h => Nat.find_min (stop_exists L R P a) h)
  refine ⟨le.trans_lt (L.bound _),fun i l => ⟨by simp [tickQueue,l],rfl⟩,
    by simp [tickQueue],fun i l => ?_⟩
  simp [tickQueue,l.ne',Nat.not_lt_of_ge l.le]

theorem ordered_step (ok : inOrder L P) (R : ℕ) (a : Letter Q C r) :
    inOrder L (tickQueue L R P a) := by
  intro i nz
  have h := (cascade_step L R P a).2
  rcases lt_trichotomy i (stopIndex L R P a) with lt|eq|gt
  · exact (nz (h.flush i lt).1).elim
  · subst i
    let j := stopIndex L R P a
    have sent : ∀ i < j, ¬ stopsAt L R P a i := fun _ h => Nat.find_min (stop_exists L R P a) h
    have here : stopsAt L R P a j := Nat.find_spec (stop_exists L R P a)
    have atj : L.rank (fullList L R P a j).prod = j := by_contra fun bad => here (Or.inl bad)
    rw [h.keep]
    refine ⟨atj,current_class ?_ atj⟩
    intro x hx
    have mem : x ∈ summaries (P j) ++ [(arrivals L R P a j).1] := by
      simpa [fullList,summaries] using hx
    rcases List.mem_append.mp mem with old|new
    · have ne : P j ≠ [] := by intro emp; simp [emp,summaries] at old
      obtain ⟨eq,same⟩ := ok j ne
      exact ((L.same _ _).mpr ⟨same x old,prod_below old⟩).trans eq |>.ge
    obtain rfl := List.mem_singleton.mp new
    exact reached_rank j sent
  · rw [h.higher i gt] at nz ⊢
    exact ok i nz

end Parity
