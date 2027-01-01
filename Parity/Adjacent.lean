module
public import Parity.Slices

@[expose] public section
namespace Parity
open scoped Classical
variable {X A R : Type} {E : Arena X A R} {N n K h : ℕ} {m : X → ℕ}

abbrev Family (E : Arena X A R) (N n K : ℕ) := ∀ i, i ≤ n → Slice E N n K i

def pairCode (K a i j : ℕ) := if i = a then j else K+j

def address (m : X → ℕ) (n K : ℕ) (x : X) (l i j : ℕ) :=
  i ≤ n ∧ i ≤ m x ∧ m x ≤ i+1 ∧ j < K ∧ l = pairCode K (m x) i j

theorem address_unique {x : X} {l i j k r : ℕ} (a : address m n K x l i j)
    (b : address m n K x l k r) : i = k ∧ j = r := by
  unfold address pairCode at *
  split_ifs at * <;> omega

def located (m : X → ℕ) (P : Family E N n K) (x : X) (l : ℕ) (q : Counts) :=
  ∃ i j, ∃ a : address m n K x l i j, i ≤ q.1 ∧ (P i a.1).ok x j q.2

def adjLink (m : X → ℕ) (P : Family E N n K) : Walk X := fun x l q p y k v =>
  ∃ i j t r, ∃ a : address m n K x l i j, address m n K y k t r ∧
    q.1 ≤ v.1 ∧ (q.1 < v.1 → q.1 < n) ∧
    (q.1 = v.1 → t < i ∨ (t = i ∧ (P i a.1).link x j q p y r v))

theorem adj_loss (m : X → ℕ) (P : Family E N n K) : Reject (adjLink m P) := by
  intro x l q p path win
  choose i j t r a b up hi step using path
  obtain ⟨k,fixq⟩ := constant_tail (fun s => n - (q s).1) (fun s =>
    Nat.sub_le_sub_left (up s) _)
  have quiet : ∀ s, i (k+s+1) < i (k+s) ∨
      (i (k+s+1) = i (k+s) ∧ (P (i (k+s)) (a _).1).link
        (x (k+s)) (j (k+s)) (q (k+s)) (p (k+s)) (x (k+s+1)) (j (k+s+1)) (q (k+s+1))) := by
    intro s
    have eq : n - (q (k+s+1)).1 = n - (q (k+s)).1 := (fixq (s+1)).trans (fixq s).symm
    obtain ⟨u,v⟩ := address_unique (a (k+s+1)) (b (k+s))
    rw [u,v]
    exact step _ (by have := up (k+s); have := hi (k+s); omega)
  obtain ⟨d,fixi⟩ := constant_tail (fun s => i (k+s)) (fun s =>
    (quiet s).elim LT.lt.le (fun h => h.1.le))
  let f := fun s => k+(d+s)
  have lost := (P (i (k+d)) (a _).1).lose (x ∘ f) (j ∘ f) (q ∘ f) (p ∘ f)
  apply lost _ ((wins_tail (p := p) (q := p ∘ f) (k+d)
    (fun u l => by simp only [Function.comp_apply,f]; congr 1; omega)).mp win)
  intro s
  have eq : i (k+(d+s)+1) = i (k+(d+s)) := (fixi (s+1)).trans (fixi s).symm
  have z := ((quiet (d+s)).resolve_left (fun h => h.ne eq)).2
  simp only [Function.comp_apply,f]
  generalize_proofs g at z
  exact (show ∀ u (le : u ≤ n), u = i (k+d) →
    (P u le).link (x (k+(d+s))) (j (k+(d+s))) (q (k+(d+s))) (p (k+(d+s)))
      (x (k+(d+s)+1)) (j (k+(d+s)+1)) (q (k+(d+s)+1)) → _ from
        fun _ _ eq h => by subst_vars; exact h) _ g (fixi s) z

-- An optional tick answers the rest of the offer from a new entry here.
-- A compulsory increment instead uses the exit of the current copy.
set_option maxHeartbeats 1600000 in
theorem adj_patch [Nonempty R] (P : Family E N n K)
    (cut : ∀ x i, requested E N n i x ↔ m x ≤ i) (nr : NoReset E) (bare : BareEnds E) :
    Nonempty (Patch E n (2*K) (fullTerms (fun x => Defender E N x (fresh 0)))) := by
  refine ⟨⟨located m P,adjLink m P,?_,?_,?_,adj_loss m P⟩⟩
  · rintro x l q ⟨i,j,a,_⟩
    unfold address pairCode at a
    split at a <;> omega
  · intro x w
    have req : requested E N n 0 x := Or.inr w
    have low := (cut x 0).mp req
    obtain ⟨j,t⟩ := (P 0 (Nat.zero_le n)).start x req
    refine ⟨pairCode K (m x) 0 j,fun q => ?_⟩
    -- The outer counter is bounded on every reachable state. For larger
    -- vectors the same table is used with its validity closed upwards.
    exact ⟨0,j,⟨Nat.zero_le _,Nat.zero_le _,by omega,(P 0 _).size _ _ _ (t q.2),rfl⟩,
      Nat.zero_le _,t _⟩
  · intro x l u t offer
    by_cases active : ∃ q, located m P x l q ∧ Can n q t (E.cmd u)
    case neg =>
      exact ⟨Classical.ofNonempty,0,fun q v h => (active ⟨q,v,h⟩).elim⟩
    obtain ⟨q₀,⟨i,j,a,iq,v₀⟩,can⟩ := active
    have input : ∀ q, located m P x l q → i ≤ q.1 ∧ (P i a.1).ok x j q.2 := by
      rintro q ⟨i',j',a',v⟩
      obtain ⟨rfl,rfl⟩ := address_unique a a'
      exact v
    have paid := paid_move can
    have select : ∃ s k, ∃ le : s ≤ n,
        (E.cmd u = .plus → s < n) ∧
        ∀ q, located m P x l q → Can n q t (E.cmd u) →
          (P s le).ok x k (spend q t).2 ∧ s ≤ (spend q t).1 ∧
          ((spend q t).1 ≤ q.1 → s = i ∧ k = j ∧ spend q t = q) := by
      cases t
      · exact ⟨i,j,a.1,fun eq => iq.trans_lt (paid.2.2.2 eq).2,
          fun q v _ => ⟨(input q v).2,(input q v).1,fun _ => ⟨rfl,rfl,rfl⟩⟩⟩
      · have le : i+1 ≤ n := iq.trans_lt (paid.2.2.1 rfl).2
        obtain ⟨k,ok⟩ := (P (i+1) le).start x ((cut _ _).mpr a.2.2.1)
        exact ⟨i+1,k,le,fun eq => (Bool.noConfusion (paid.2.2.2 eq).1),
          fun q v _ => ⟨ok _,Nat.succ_le_succ (input _ v).1,by simp [spend,fresh]⟩⟩
    obtain ⟨s,k,le,p,sel⟩ := select
    obtain ⟨r,j',reply⟩ := (P s le).reply x k u offer p
    have info : ∀ q, located m P x l q → Can n q t (E.cmd u) →
        E.ok x u r ∧ ∀ y, E.dest x u r = some y →
          let z := go q t (E.cmd u)
          m y ≤ s+1 ∧ q.1 ≤ z.1 ∧ (q.1 < z.1 → q.1 < n) ∧
          ((s < m y ∨ s = m y) → ordinary (E.cmd u) →
            (P s le).ok y j' z.2) ∧
          (ordinary (E.cmd u) → s ≤ z.1 ∧
            (q.1 = z.1 → s = i ∧
              (P s le).link x j q (E.priority x u r) y j' z)) ∧
          (¬ ordinary (E.cmd u) → q.1 < z.1 ∧ s+1 ≤ z.1) := by
      intro q v h
      obtain ⟨ok,low,stable⟩ := sel q v h
      obtain ⟨l',same,_,_⟩ := paid_move h
      obtain ⟨good,step⟩ := reply _ ok l'
      refine ⟨good,fun y dst => ?_⟩
      have g := step y dst
      rw [same] at g
      have nr' := nr _ _ _ _ offer dst
      have nb' := bare _ _ _ _ offer dst
      have up := outer_increase (t := t) (q := q) nr' nb'
      refine ⟨(cut _ _).mp g.1,up,?_,fun _ ord => (g.2 ord).1,?_,?_⟩
      · cases e : E.cmd u <;> rw [e] at h <;> cases t <;>
          simp [go,spend,fresh,Can] at h ⊢ <;> omega
      · intro ord
        have eq : (go q t (E.cmd u)).1 = (spend q t).1 := by
          cases e : E.cmd u <;> rw [e] at ord <;> first | rfl | exact False.elim ord
        refine ⟨low.trans eq.ge,fun z => ?_⟩
        obtain ⟨a',b',c'⟩ := stable (eq.symm.trans z.symm).le
        have link := (g.2 ord).2
        rw [b',c'] at link
        exact ⟨a',link⟩
      · intro no
        have eq : E.cmd u = .plus := by
          cases e : E.cmd u with
          | plus => rfl
          | inner => rw [e] at no; exact (no trivial).elim
          | reset => exact (nr' e).elim
          | bare => exact (nb' e).elim
        rw [eq] at h ⊢
        rw [h.1] at low
        exact ⟨Nat.lt_succ_self _,Nat.succ_le_succ low⟩
    cases dst : E.dest x u r with
    | none =>
      exact ⟨r,0,fun q v h => ⟨(info q v h).1,by simp [dst]⟩⟩
    | some y =>
      have bound := ((info _ ⟨i,j,a,iq,v₀⟩ can).2 _ dst).1
      by_cases keep : ordinary (E.cmd u) ∧ s ≤ m y
      · refine ⟨r,pairCode K (m y) s j',fun q v h => ⟨(info q v h).1,fun y' d => ?_⟩⟩
        have eqy := Option.some.inj (d.symm.trans dst)
        subst y'
        obtain ⟨_,up,cap,out,ord,_⟩ := (info q v h).2 _ d
        have z := out (lt_or_eq_of_le keep.2) keep.1
        have b : address m n K y (pairCode K (m y) s j') s j' :=
          ⟨le,keep.2,bound,(P s le).size _ _ _ z,rfl⟩
        refine ⟨trivial,fun _ => ⟨⟨s,j',b,(ord keep.1).1,z⟩,
          i,j,s,j',a,b,up,cap,fun eq => Or.inr ?_⟩⟩
        obtain ⟨si,link⟩ := (ord keep.1).2 eq
        subst s
        exact ⟨rfl,link⟩
      · have small : m y ≤ n := by
          by_cases lt : s < n
          · omega
          have ord : ordinary (E.cmd u) := by
            cases e : E.cmd u with
            | inner => trivial
            | plus => exact (lt (p e)).elim
            | reset => exact (nr _ _ _ _ offer dst e).elim
            | bare => exact (bare _ _ _ _ offer dst e).elim
          exact (lt_of_not_ge (fun a => keep ⟨ord,a⟩)).le.trans le
        obtain ⟨k',start⟩ := (P (m y) small).start y ((cut _ _).mpr le_rfl)
        refine ⟨r,pairCode K (m y) (m y) k',fun q v h => ⟨(info q v h).1,fun y' d => ?_⟩⟩
        have eq := Option.some.inj (d.symm.trans dst)
        subst y'
        obtain ⟨_,up,cap,_,ord,other⟩ := (info q v h).2 _ dst
        have b : address m n K y (pairCode K (m y) (m y) k') (m y) k' :=
          ⟨small,le_rfl,Nat.le_succ _,(P _ small).size _ _ _ (start 0),rfl⟩
        refine ⟨trivial,fun _ => ⟨⟨m y,k',b,?_,start _⟩,
          i,j,m y,k',a,b,up,cap,fun z => Or.inl ?_⟩⟩
        · by_cases o : ordinary (E.cmd u)
          · exact (le_of_not_ge (fun g => keep ⟨o,g⟩)).trans (ord o).1
          · exact bound.trans (other o).2
        · have o : ordinary (E.cmd u) := by_contra fun no => (other no).1.ne z
          exact ((lt_of_not_ge (fun g => keep ⟨o,g⟩))).trans_eq ((ord o).2 z).1

end Parity
