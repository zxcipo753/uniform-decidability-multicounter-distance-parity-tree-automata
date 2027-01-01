module
public import Parity.ScanRule

@[expose] public section
namespace Parity
set_option maxHeartbeats 1500000
variable {Q : Type} {k : ℕ}

theorem comparison_pad (P : Program Q k) (a tag : Bool) (n : ℕ) (t : Tape k)
    (x y : ℕ) (b : Bool) :
    canScan P a tag n t (waiting b) (twoCounts x y) ↔ Pad x y b.toNat n := by
  constructor
  · intro w
    by_contra bad
    let : Nonempty (Opp k a) := ⟨mainReply a⟩
    let D := fun z : Current (Option (Flags k)) (Phase Q k) 2 =>
      z.2.1 = waiting b ∧ ∃ i j, z.2.2 = twoCounts i j ∧ ¬Pad i j b.toNat n
    refine bad_region (scanGame P a tag n) D ?_ _ ⟨rfl,x,y,rfl,bad⟩ w
    rintro ⟨s,p,v⟩ ⟨(e : p = _),i,j,(eq : v = _),f⟩
    subst p v
    refine ⟨rfl,?_⟩
    rintro ⟨o,d⟩
    refine ⟨mainReply a,fun z h => ?_⟩
    cases d
    · have fail : execute pairTest n (twoCounts i j) (testNow b) = none := by
        by_contra ne
        obtain ⟨le,lt⟩ := (end_check n i j b).mp ne
        exact f ⟨0,le,lt⟩
      have he : (scanGame P a tag n).step (s,waiting b,twoCounts i j)
          (o,false) (mainReply a) =
          (execute pairTest n (twoCounts i j) (testNow b)).map
            (fun v => (descend s false,resultOf true,v)) := by cases a <;> rfl
      rw [he,fail] at h
      contradiction
    · have he : (scanGame P a tag n).step (s,waiting b,twoCounts i j)
          (o,true) (mainReply a) =
          (execute pairTest n (twoCounts i j) bothUp).map
            (fun v => (descend s false,waiting b,v)) := by cases a <;> rfl
      rw [he,lift_both,Option.map_some] at h
      cases h
      refine ⟨rfl,i+1,j+1,rfl,?_⟩
      rintro ⟨m,h,l⟩
      exact f ⟨m+1,by omega,by omega⟩
  rintro ⟨d,h,l⟩
  induction d generalizing t x y with
  | zero => exact (delay_step ..).mpr (.inl ⟨h,l⟩)
  | succ d ih =>
    rw [delay_step]
    exact .inr (ih _ _ _ (by omega) (by omega))

def tally (l : Lens k) (m : ℕ) (i j : Values k) : Values 2 :=
  match l with
  | none => twoCounts m 0
  | some (r,b) => if b then twoCounts (i r) (j r) else twoCounts (j r) (i r)

def countOp (i : Values k) (u : Fin k → Fin 3) (d : Fin 3) (r : Fin k) :=
  i r + if u r = d then 1 else 0

theorem tally_step (l : Lens k) (m n : ℕ) (i j : Values k) (u : Fin k → Fin 3) :
    execute pairTest n (tally l m i j) (counted l u) =
      some (tally l (m+1) (countOp i u 1) (countOp j u 2)) := by
  rcases l with _|⟨r,b⟩
  · apply congrArg some
    funext e
    rcases e with ⟨_|_|z,h⟩ <;> rfl
  simp only [tally,counted,countOp]
  generalize u r = d
  rcases d with ⟨_|_|_|z,h⟩
  case succ.succ.succ => omega
  all_goals
    cases b <;> simp [execute] <;> funext w <;> rcases w with ⟨_|_|z,hz⟩ <;>
      first | rfl | omega

def afford (i j : Values k) (n : ℕ) (r : Fin k) (b : Bool) :=
  if b then Pad (i r) (j r) 1 n else Pad (j r) (i r) 0 n

theorem compare_afford (P : Program Q k) (a tag : Bool) (n m : ℕ) (t : Tape k)
    (i j : Values k) (r : Fin k) (b : Bool) :
    scanAfter P a tag n t (tally (some (r,b)) m i j) (waiting b,[]) ↔
      afford i j n r b := by
  rw [scan_after P a tag n t _ (tally _ _ _ _) _ _ rfl]
  cases b <;> simp [tally,comparison_pad,afford]

end Parity
