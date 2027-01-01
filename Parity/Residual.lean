module
public import Parity.InnerSyntax

@[expose] public section
namespace Parity
open scoped Classical
variable {X A R I : Type} {E : Arena X A R} {N n i h K : ℕ}
  {x y : X} {u : A} {q : Counts} {t : Bool}

def requested (E : Arena X A R) (N n i : ℕ) (x : X) :=
  n < i ∨ Defender E N x (fresh i)

noncomputable def innerGame (E : Arena X A R) (N n h i : ℕ) :=
  reduceArena E h i n (requested E N n (i+1))

def arrived (i : ℕ) (v : Digits) : Counts := (i,v)

theorem realize_junior (E : Arena X A R) (N n h i : ℕ) (le : n ≤ N) :
    ∀ x (z : A × Cmd) t, ∃ v, ∀ q, (innerGame E N n h i).offer x z → Can N q t z.2 →
      E.offer x v ∧ SameData E x z.1 v ∧ Can N (arrived i (consD q)) false (E.cmd v) ∧
      (ordinary (E.cmd z.1) →
        go (arrived i (consD q)) false (E.cmd v) = arrived i (consD (go q t z.2))) ∧
      (E.cmd z.1 = .plus → go (arrived i (consD q)) false (E.cmd v) = fresh (i+1)) := by
  rintro x ⟨u,d⟩ t
  by_cases g : (innerGame E N n h i).offer x (u,d) ∧ ∃ q, Can N q t d
  case neg => exact ⟨u,fun q a l => (g ⟨a,q,l⟩).elim⟩
  have o := g.1.2
  by_cases a : ordinary (E.cmd u)
  · rw [ite_eq_left a] at o
    have ex : expandable (variants E x u) d := o.1
    obtain ⟨w,c⟩ := g.2
    have l : admissible d t := by
      cases d with
      | inner => trivial
      | plus => exact c.1
      | reset => exact c
      | bare => exact (ex.1 rfl).elim
    obtain ⟨v,vo,cmd,same⟩ := ex.2 t l
    refine ⟨v,fun q _ can => ⟨vo,same,?_,?_,?_⟩⟩
    · rw [cmd]
      exact ⟨by simp,(inner_semantics l q N).1.mpr can⟩
    · intro _
      rw [cmd]
      exact Prod.ext rfl (inner_semantics l q N).2
    · intro eq
      change E.cmd u = .plus at eq
      rw [eq] at a
      exact False.elim a
  · rw [ite_eq_right a] at o
    refine ⟨u,fun q _ _ => ⟨g.1.1,⟨rfl,rfl,rfl⟩,?_,fun h => (a h).elim,?_⟩⟩
    · cases eq : E.cmd u with
      | plus => exact ⟨rfl,(o.2 eq).trans_le le⟩
      | reset | bare => rfl
      | inner => rw [eq] at a; exact (a trivial).elim
    · change E.cmd u = .plus → _
      intro eq; rw [eq]; rfl

theorem residual_request {T : Table X A R I} {V : State X I → Prop}
    (defend : Defense E N T V) (le : n ≤ N) (a : I) (v : Digits)
    (atY : V ⟨y,a,arrived i v⟩) : requested E N n (i+1) y := by
  by_cases hi : n < i+1
  · exact Or.inl hi
  · exact Or.inr (one_unit_shift (by omega) ⟨I,T,V,a,defend,atY⟩)

set_option maxHeartbeats 900000 in
theorem inner_defender (bare : BareEnds E) (nr : NoReset E) (le : n ≤ N)
    (win : Defender E N x (fresh i)) (h : ℕ) :
    Defender (innerGame E N n h i) N x (fresh 0) := by
  obtain ⟨I,T,V,k,defend,start⟩ := win
  let F := innerGame E N n h i
  choose v hv using realize_junior E N n h i le
  let lift := fun c : State X I => (⟨c.point,c.slot,arrived i (consD c.counts)⟩ : State X I)
  let S : Table X (A × Cmd) R I := fun x j z t => T x j (v x z t) false
  let W := V ∘ lift
  have info : ∀ c z t, W c → enabled F N c z t →
      F.ok c.point z (ans S c z t).1 ∧ ∀ y, F.dest c.point z (ans S c z t).1 = some y →
        let d := nextState F S c z t y
        W d ∧ ∃ m, Edge E N T V (lift c) (lift d) (F.priority c.point z (ans S c z t).1) m := by
    intro c z t w l
    let u := v c.point z t
    let r := (ans S c z t).1
    obtain ⟨o,⟨ok,dest,pr⟩,can,keep,plus⟩ := hv _ _ _ _ l.1 l.2
    have legal : enabled E N (lift c) u false := ⟨o,can⟩
    have res := defend.reply _ _ _ w legal
    have old : ∀ y, E.dest c.point z.1 r = some y → V (nextState E T (lift c) u false y) :=
      fun y d => res.2 y (by rw [dest] at d; exact d)
    refine ⟨⟨?_,?_⟩,?_⟩
    · change E.ok c.point z.1 r
      rw [ok]
      exact res.1
    · intro y d
      have g := old y d
      by_cases a : ordinary (E.cmd z.1)
      · rw [nextState] at g
        change V ⟨y,_,go (arrived i (consD c.counts)) false (E.cmd u)⟩ at g
        rw [keep a] at g
        exact residual_request defend le _ _ g
      · have p : E.cmd z.1 = .plus := by
          have notR := nr _ _ _ _ l.1.1 d
          have notB := bare _ _ _ _ l.1.1 d
          cases eq : E.cmd z.1 with
          | plus => rfl
          | inner => rw [eq] at a; exact (a trivial).elim
          | reset => exact (notR eq).elim
          | bare => exact (notB eq).elim
        rw [nextState] at g
        change V ⟨y,_,go (arrived i (consD c.counts)) false (E.cmd u)⟩ at g
        rw [plus p] at g
        exact Or.inr ⟨I,T,V,_,defend,g⟩
    · intro y d
      obtain ⟨a,dst⟩ := reduced_dest d
      have eq : lift (nextState F S c z t y) = nextState E T (lift c) u false y := by
        change State.mk y (ans S c z t).2 _ = State.mk y (ans S c z t).2
          (go (arrived i (consD c.counts)) false (E.cmd u))
        rw [keep a]; rfl
      refine ⟨show V (lift _) from eq.symm ▸ old y dst,_,w,u,false,y,legal,?_,eq,?_,rfl⟩
      · rw [dest] at dst; exact dst
      · change E.priority c.point z.1 r = E.priority c.point u r
        rw [pr]
  refine ⟨I,S,W,k,⟨?_,?_⟩,?_⟩
  · intro c z t w l
    have s := info c z t w l
    exact ⟨s.1,fun y d => (s.2 y d).1⟩
  · intro c p m path
    have step : ∀ j, ∃ r, Edge E N T V (lift (c j)) (lift (c (j+1))) (p j) r := by
      intro j
      obtain ⟨w,z,t,y,l,d,eq,pr,_⟩ := path j
      rw [eq,pr]
      exact ((info _ _ _ w l).2 _ d).2
    choose r links using step
    exact defend.infinite (lift ∘ c) p r links
  · have zero : consD (fresh 0) = 0 := by funext j; cases j <;> rfl
    change V ⟨x,k,arrived i (consD (fresh 0))⟩
    rw [zero]
    exact start

end Parity
