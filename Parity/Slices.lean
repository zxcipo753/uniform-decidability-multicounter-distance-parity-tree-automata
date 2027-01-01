module
public import Parity.Residual

@[expose] public section
namespace Parity
open scoped Classical

variable {X A R : Type} {E : Arena X A R} {N n K h i : ℕ}
  {x : X} {d : Cmd} {q : Counts} {t : Bool}

structure Slice (E : Arena X A R) (N n K i : ℕ) where
  ok : X → ℕ → Digits → Prop
  link : Walk X
  size : ∀ x j v, ok x j v → j < K
  start : ∀ x, requested E N n i x → ∃ j, ∀ v, ok x j v
  reply : ∀ x j u, E.offer x u → (E.cmd u = .plus → i < n) → ∃ r k, ∀ q : Counts,
    ok x j q.2 → Can n q false (E.cmd u) → E.ok x u r ∧
    ∀ y, E.dest x u r = some y → requested E N n (i+1) y ∧
      (ordinary (E.cmd u) → let z := go q false (E.cmd u)
                           ok y k z.2 ∧ link x j q (E.priority x u r) y k z)
  lose : Reject link

theorem choose_inner (lev : Levels E (h+2)) (N : ℕ) {u : A}
    (o : E.offer x u) (p : E.cmd u = .plus → i < n) :
    ∃ d t, (innerGame E N n (h+1) i).offer x (u,d) ∧ ∀ q : Counts,
      Can n q false (E.cmd u) → Can n (unconsD q.2) t d ∧
      (ordinary (E.cmd u) → unconsD (go q false (E.cmd u)).2 = go (unconsD q.2) t d) := by
  by_cases a : ordinary (E.cmd u)
  · obtain ⟨L,eq⟩ : ∃ L, E.cmd u = .inner L := by
      cases e : E.cmd u with
      | inner => exact ⟨_,rfl⟩
      | plus | bare | reset => rw [e] at a; exact False.elim a
    obtain ⟨d,t,ad,k,ex,g⟩ := lev.2 x u L o eq
    refine ⟨d,t,⟨o,by rw [ite_eq_left a]; exact ⟨ex,g⟩⟩,?_⟩
    rw [eq,k]
    intro q l
    have z := inner_uncons ad q.2 n
    exact ⟨z.1.mp l.2,fun _ => z.2⟩
  · exact ⟨.bare,false,⟨o,by rw [ite_eq_right a]; exact ⟨rfl,p⟩⟩,
      fun _ _ => ⟨rfl,fun h => (a h).elim⟩⟩

theorem get_slice [Nonempty R] (lev : Levels E (h+2)) (bare : BareEnds E) (nr : NoReset E)
    (le : n ≤ N) (atI : i ≤ n) (resp : Follow (innerGame E N n (h+1) i) N n K) :
    Nonempty (Slice E N n K i) := by
  obtain ⟨T,V,g,init⟩ := resp
  have d := upward g
  let D := innerGame E N n (h+1) i
  let U := fun c : State X (Fin K) => ∃ w, w ≤ c.counts ∧ V ⟨c.point,c.slot,w⟩
  let F := fun (x : X) (j : ℕ) (v : Digits) => ∃ k : j < K, U ⟨x,⟨j,k⟩,unconsD v⟩
  let L : Walk X := fun x j q p y l v =>
    ∃ (a : j < K) (b : l < K) (m : Option ℕ), Edge D n T U
      ⟨x,⟨j,a⟩,unconsD q.2⟩ ⟨y,⟨l,b⟩,unconsD v.2⟩ p m
  refine ⟨⟨F,L,fun _ _ _ f => f.choose,?_,?_,?_⟩⟩
  · intro x r
    obtain ⟨j,v⟩ := init x (inner_defender bare nr le (r.resolve_left atI.not_gt) _)
    exact ⟨j.val,fun _ => ⟨j.isLt,_,⟨Nat.zero_le _,fun _ => Nat.zero_le _⟩,v⟩⟩
  · intro x j u o p
    by_cases k : j < K
    case neg => exact ⟨Classical.ofNonempty,0,fun _ f => (k f.choose).elim⟩
    obtain ⟨c,t,a,z⟩ := choose_inner lev N o p
    let r := T x ⟨j,k⟩ (u,c) t
    refine ⟨r.1,r.2.val,?_⟩
    rintro q ⟨_,v⟩ can
    have legal := z q can
    have s := d.reply ⟨x,⟨j,k⟩,unconsD q.2⟩ (u,c) t v ⟨a,legal.1⟩
    refine ⟨s.1.1,fun y dst => ⟨s.1.2 y dst,fun ord => ?_⟩⟩
    have stay : D.dest x (u,c) r.1 = some y := by
      simp [D,innerGame,reduceArena,ord,dst]
    have eq := legal.2 ord
    refine ⟨⟨r.2.isLt,?_⟩,k,r.2.isLt,_,v,(u,c),t,y,⟨a,legal.1⟩,stay,?_,rfl,rfl⟩
    · rw [eq]; exact s.2 y stay
    · rw [eq]; rfl
  · intro x j q p path
    choose a b m edge using path
    exact d.infinite (fun t => ⟨x t,⟨j t,a t⟩,unconsD (q t).2⟩) p m edge

theorem threshold (E : Arena X A R) (N n : ℕ) :
    ∃ m : X → ℕ, ∀ x i, requested E N n i x ↔ m x ≤ i := by
  have ex : ∀ x, ∃ i, requested E N n i x := fun _ => ⟨n+1,Or.inl (Nat.lt_succ_self _)⟩
  refine ⟨fun x => Nat.find (ex x),fun x i => ⟨fun v => Nat.find_min' (ex x) v,?_⟩⟩
  intro le
  rcases Nat.find_spec (ex x) with hi|⟨I,T,V,j,d,v⟩
  · exact Or.inl (hi.trans_le le)
  · exact Or.inr ⟨Memo I,simulate E T,aligned N V,(j,fresh _,false),aligned_defense d,
      v,le,le_rfl⟩

theorem paid_move (l : Can n q t d) :
    Can n (spend q t) false d ∧ go (spend q t) false d = go q t d ∧
    (t = true → ordinary d ∧ q.1 < n) ∧ (d = .plus → t = false ∧ q.1 < n) := by
  cases d with
  | inner us => exact ⟨⟨by simp,l.2⟩,rfl,fun a => ⟨trivial,l.1 a⟩,by simp⟩
  | plus => rw [l.1]; exact ⟨⟨rfl,l.2⟩,rfl,by simp,fun _ => ⟨rfl,l.2⟩⟩
  | reset | bare => simp only [Can] at l; subst t; exact ⟨rfl,rfl,by simp,by simp⟩

end Parity
