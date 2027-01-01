module
public import Parity.Positional
public import Parity.Register

@[expose] public section
namespace Parity

variable {X A R I : Type} {E : Arena X A R} {d N n K : ℕ}

def BoundedPriorities (E : Arena X A R) (d : ℕ) :=
  ∀ x u v y, E.offer x u → E.dest x u v = some y → E.priority x u v ≤ d

def arenaRule (E : Arena X A R) (N : ℕ) : Rule (X × Counts) :=
  fun x T => ∀ u t, E.offer x.1 u → Can N x.2 t (E.cmd u) →
    ∃ v, E.ok x.1 u v ∧ ∀ y, E.dest x.1 u v = some y →
      T (E.priority x.1 u v) (y,go x.2 t (E.cmd u))

def projectState (c : State X I) : X × Counts := (c.point,c.counts)

-- The dual policy can be played against the actual memory of any
-- purported defense, including a strategy that remembers all history.
theorem excludes_defense {D : X × Counts → Prop} {T : Table X A R I}
    {V : State X I → Prop} {c : State X I} (bd : BoundedPriorities E d)
    (p : Region (dual (arenaRule E N)) (d+1) (¬ False) D)
    (defend : Defense E N T V) (v : V c) : ¬ D (projectState c) := by
  classical
  intro dc
  obtain ⟨F,h,closed,w⟩ := p
  let Z := {z : State X I // V z ∧ D (projectState z)}
  have step : ∀ z : Z, ∃ (y : Z) (a : ℕ) (m : Option ℕ),
      Edge E N T V z.val y.val a m ∧ a < d+1 ∧
        F (projectState z.val) a (projectState y.val) := by
    intro z
    have l := h _ z.property.2
    unfold dual arenaRule at l
    push Not at l
    obtain ⟨u,t,offer,can,attack⟩ := l
    have g : enabled E N z.val u t := ⟨offer,can⟩
    obtain ⟨ok,next⟩ := defend.reply _ _ _ z.property.1 g
    obtain ⟨y,dst,edge⟩ := attack _ ok
    have lt := Nat.lt_succ_of_le (bd _ _ _ _ offer dst)
    exact ⟨⟨_,next y dst,closed _ _ _ z.property.2 lt edge⟩,_,_,
      ⟨z.property.1,u,t,y,g,dst,rfl,rfl,rfl⟩,lt,edge⟩
  choose next a m good using step
  let z := fun j => Nat.rec (motive := fun _ => Z) ⟨c,v,dc⟩ (fun _ => next) j
  exact defend.infinite (fun i => (z i).val) (a ∘ z) (m ∘ z) (fun i => (good (z i)).1)
    ((w (fun i => projectState (z i).val) _ (fun i => ⟨(z i).property.2,(good (z i)).2⟩)).mpr
      (fun x => x))

theorem simultaneous_policy (bd : BoundedPriorities E d) (N : ℕ) :
    ∃ D, Region (arenaRule E N) (d+1) False D ∧
      ∀ x q, Defender E N x q → D (x,q) := by
  obtain ⟨D,r,s⟩ := positional (arenaRule E N) (d+1) False
  refine ⟨D,r,?_⟩
  rintro x q ⟨I,T,V,i,h,v⟩
  exact not_not.mp (excludes_defense bd s h v)

-- An arena with only an outer count. Idle commands have empty inner
-- instruction lists. The optional outer tick is still allowed on them.
def SingleLevel (E : Arena X A R) :=
  ∀ x u, E.offer x u → ∀ us, E.cmd u = .inner us → us = []

def NoReset (E : Arena X A R) :=
  ∀ x u v y, E.offer x u → E.dest x u v = some y → E.cmd u ≠ .reset

def simulated (a : ℕ) (cmd : Cmd) := match cmd with
  | .plus => a+1
  | .inner _ => a
  | _ => 0

theorem outer_only {a : ℕ} {q : Counts} {t : Bool} {cmd : Cmd}
    (single : ∀ us, cmd = .inner us → us = []) (le : n ≤ N) (old : a ≤ q.1)
    (legal : Can n q t cmd) :
    Can N (fresh a) false cmd ∧ go (fresh a) false cmd = fresh (simulated a cmd) ∧
    simulated a cmd ≤ (go q t cmd).1 ∧
    (cmd ≠ .reset → (go q t cmd).1 ≤ q.1 → simulated a cmd ≤ a) ∧
    ((go q t cmd).1 ≤ n ∨ (go q t cmd).1 = q.1) := by
  cases cmd with
  | inner us =>
    obtain rfl := single us rfl
    cases t <;> simp [go,spend,fresh,simulated,Can,canInner,doInner] at * <;> omega
  | plus =>
    simp [go,simulated,fresh,Can] at *
    omega
  | reset | bare => simp [go,simulated,Can,fresh] at *

def BareEnds (E : Arena X A R) :=
  ∀ x u v y, E.offer x u → E.dest x u v = some y → E.cmd u ≠ .bare

theorem outer_increase {q : Counts} {t : Bool} {cmd : Cmd} (nr : cmd ≠ .reset)
    (nb : cmd ≠ .bare) : q.1 ≤ (go q t cmd).1 := by
  cases cmd <;> cases t <;> simp_all [go,spend,fresh]

theorem first_count (D : X × Counts → Prop) :
    ∃ f : X → ℕ, ∀ x a, D (x,fresh a) → D (x,fresh (f x)) ∧ f x ≤ a := by
  classical
  let W := fun x => ∃ a, D (x,fresh a)
  refine ⟨fun x => if h : W x then Nat.find h else 0,?_⟩
  intro x a h
  have w : W x := ⟨a,h⟩
  simp only [dite_eq_left w]
  exact ⟨Nat.find_spec w,Nat.find_min' w h⟩

-- Along any legal path without resets, the real outer count stabilizes.
-- From that time on the least winning count cannot increase. Eventually
-- each edge therefore follows the positional policy without redirection.
theorem outer_suffix {x : ℕ → X} {m : X → ℕ} {a : ℕ → ℕ} {cmd : ℕ → Cmd}
    (limit : ∀ i, a i ≤ n) (rise : ∀ i, a i ≤ a (i+1))
    (low : ∀ i, m (x (i+1)) ≤ simulated (m (x i)) (cmd i))
    (quiet : ∀ i, a (i+1) ≤ a i → simulated (m (x i)) (cmd i) ≤ m (x i)) :
    ∃ l, ∀ j, m (x (l+j+1)) = simulated (m (x (l+j))) (cmd (l+j)) := by
  obtain ⟨b,stop⟩ := constant_tail (fun i => n - a i)
    (fun i => Nat.sub_le_sub_left (rise i) n)
  have small : ∀ j, simulated (m (x (b+j))) (cmd (b+j)) ≤ m (x (b+j)) := by
    intro j
    apply quiet
    have eq : n - a (b+j+1) = n - a (b+j) := (stop (j+1)).trans (stop j).symm
    have bound1 := limit (b+j)
    have bound2 := limit (b+j+1)
    omega
  obtain ⟨c,still⟩ := constant_tail (fun j => m (x (b+j)))
    (fun j => (low (b+j)).trans (small j))
  refine ⟨b+c,fun j => le_antisymm (low _) ?_⟩
  rw [Nat.add_assoc b c j]
  exact (small (c+j)).trans ((still j).trans (still (j+1)).symm).le

set_option maxHeartbeats 1000000 in
theorem one_level_no_reset [Nonempty R] (bd : BoundedPriorities E d) (single : SingleLevel E)
    (bare : BareEnds E) (none : NoReset E) (le : n ≤ N) (pos : 0 < K) :
    Follow E N n K := by
  classical
  obtain ⟨D,⟨P,h,c,w⟩,all⟩ := simultaneous_policy bd N
  obtain ⟨m,hm⟩ := first_count D
  let f := fun x => (x,fresh (m x))
  have moves : ∀ x u, ∃ v, D (f x) → E.offer x u → Can N (fresh (m x)) false (E.cmd u) →
      E.ok x u v ∧ ∀ y, E.dest x u v = some y →
        P (f x) (E.priority x u v) (y,go (fresh (m x)) false (E.cmd u)) := by
    intro x u
    by_cases ok : D (f x) ∧ E.offer x u ∧ Can N (fresh (m x)) false (E.cmd u)
    · obtain ⟨v,g⟩ := h _ ok.1 u false ok.2.1 ok.2.2
      exact ⟨v,fun _ _ _ => g⟩
    · exact ⟨Classical.ofNonempty,fun a b z => (ok ⟨a,b,z⟩).elim⟩
  choose rep hr using moves
  let T : Table X A R (Fin K) := fun x i u _ => (rep x u,i)
  let V := fun z : State X (Fin K) => D (f z.point) ∧ m z.point ≤ z.counts.1 ∧ z.counts.1 ≤ n
  have aux : ∀ z u t, V z → enabled E n z u t →
      E.ok z.point u (rep z.point u) ∧
      ∀ y, E.dest z.point u (rep z.point u) = some y →
        let a := simulated (m z.point) (E.cmd u)
        let q := go z.counts t (E.cmd u)
        V (nextState E T z u t y) ∧ z.counts.1 ≤ q.1 ∧ m y ≤ a ∧
        (q.1 ≤ z.counts.1 → a ≤ m z.point) ∧
        P (f z.point) (E.priority z.point u (rep z.point u)) (y,fresh a) := by
    intro z u t v l
    obtain ⟨ok,eq,lt,quiet,limit⟩ := outer_only (single _ _ l.1) le v.2.1 l.2
    obtain ⟨reply,dst⟩ := hr _ _ v.1 l.1 ok
    refine ⟨reply,?_⟩
    intro y e
    have step := dst y e
    rw [eq] at step
    have minAt := hm y _ (c _ _ _ v.1 (Nat.lt_succ_of_le (bd _ _ _ _ l.1 e)) step)
    have nr := none _ _ _ _ l.1 e
    exact ⟨⟨minAt.1,minAt.2.trans lt,limit.elim id (fun g => g.le.trans v.2.2)⟩,
      outer_increase nr (bare _ _ _ _ l.1 e),minAt.2,quiet nr,step⟩
  refine ⟨T,V,⟨?_,?_⟩,?_⟩
  · intro z u t v l
    have r := aux z u t v l
    exact ⟨r.1,fun y dst => (r.2 y dst).1⟩
  · intro z p marks path win
    choose u t y legal dest eq pr _ using fun j => (path j).2
    let x := fun i => (z i).point
    let a := fun i => (z i).counts.1
    let cmd := fun i => E.cmd (u i)
    have walk : ∀ j, a j ≤ a (j+1) ∧ m (x (j+1)) ≤ simulated (m (x j)) (cmd j) ∧
        (a (j+1) ≤ a j → simulated (m (x j)) (cmd j) ≤ m (x j)) ∧
        P (f (x j)) (p j) (x (j+1),fresh (simulated (m (x j)) (cmd j))) := by
      intro j
      unfold a x
      rw [eq j,pr j]
      exact ((aux _ _ _ (path j).1 (legal j)).2 _ (dest j)).2
    obtain ⟨l,stable⟩ := outer_suffix (n := n) (m := m) (x := x) (a := a) (cmd := cmd)
      (fun j => (path j).1.2.2) (fun j => (walk j).1)
      (fun j => (walk j).2.1) (fun j => (walk j).2.2.1)
    apply (w (fun j => f (x (l+j))) (fun j => p (l+j)) ?_).mp
    · exact (wins_tail (p := p) l (fun j h' => by rw [Nat.add_sub_of_le h'])).mp win
    intro j
    let i := l+j
    have lt : p i < d+1 := by
      rw [pr i]
      exact Nat.lt_succ_of_le (bd _ _ _ _ (legal i).1 (dest i))
    refine ⟨(path i).1.1,lt,?_⟩
    change P _ _ (x (l+j+1),fresh (m (x (l+j+1))))
    rw [stable j]
    exact (walk i).2.2.2
  · intro x win
    obtain ⟨dx,l⟩ := hm x 0 (all _ _ win)
    exact ⟨⟨0,pos⟩,dx,l,Nat.zero_le n⟩

end Parity
