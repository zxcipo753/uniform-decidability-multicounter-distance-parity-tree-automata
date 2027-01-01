module
public import Parity.Defense

@[expose] public section
namespace Parity

variable {X A R I : Type} {E : Arena X A R} {N b n a e K : ℕ}
  {T : Table X A R I} {V : State X I → Prop} {r : State X I → Rank}
  {s : Bool} {θ : Rank} {c z : State X I} {u : A} {t : Bool}

def test (s : Bool) (θ γ : Rank) := if s then γ < θ else γ ≤ θ

theorem test_le {γ δ : Rank} (h : γ ≤ δ) (u : test s θ δ) : test s θ γ := by
  cases s
  · exact h.trans (show δ ≤ θ from u)
  · exact h.trans_lt (show δ < θ from u)

theorem test_strict {γ δ : Rank} (h : γ < δ) (u : test s θ δ) : γ < θ := by
  cases s
  · exact h.trans_le (show δ ≤ θ from u)
  · exact h.trans (show δ < θ from u)

-- Lower cuts of the minimum height. A losing position belongs to no cut.
def Under (E : Arena X A R) (N e : ℕ) (s : Bool) (θ : Rank) (x : X) (a : ℕ) :=
  ∃ (I : Type) (T : Table X A R I) (V : State X I → Prop) (r : State X I → Rank) (i : I),
    Defense E N T V ∧ Ranked E N e T V r ∧ V ⟨x,i,fresh a⟩ ∧ test s θ (r ⟨x,i,fresh a⟩)

theorem shifted_rank (d : Defense E N T V) (rank : Ranked E N e T V r)
    (v : V c) (h : test s θ (r c)) (lt : c.counts.1 < N) (le : c.counts.1+1 ≤ a) :
    Under E N e s θ c.point a :=
  ⟨Memo I,simulate E T,aligned N V,r ∘ old,(c.slot,c.counts,true),aligned_defense d,
    fun _ _ _ _ g => rank _ _ _ _ (map_extension g),⟨v,lt,le⟩,h⟩

def Requirement (X : Type) := X → Option ℕ → Prop

def guarantees (E : Arena X A R) (N e : ℕ) (s : Bool) (θ : Rank) (h : ℕ) :
    Requirement X
  | y, none => Under E N e s θ y h
  | y, some f => if f = e then Under E N e true θ y 0 else Under E N e s θ y 0

-- Preserve each existing terminal before testing the destination.
def stop (E : Arena X A R) (e : ℕ) (U : Requirement X) : Arena X A R :=
  { E with
    ok := fun x u v => E.ok x u v ∧ ∀ y, E.dest x u v = some y → U y (resetMark E x u v)
    dest := fun x u v => if resetMark E x u v = some e then none else E.dest x u v }

def Follow (E : Arena X A R) (N n K : ℕ) :=
  ∃ (T : Table X A R (Fin K)) (V : State X (Fin K) → Prop), Defense E n T V ∧
    ∀ x, Defender E N x (fresh 0) → ∃ i, V ⟨x,i,fresh 0⟩

def SegmentGraph (E : Arena X A R) (n K e : ℕ) (S : X → Prop) (U : Requirement X) :=
  ∃ (T : Table X A R (Fin K)) (V : State X (Fin K) → Prop),
    Defense (stop E e U) n T V ∧ ∀ x, S x → ∃ i, V ⟨x,i,fresh 0⟩

def watch (a b : ℕ) (V : State X I → Prop) (r : State X I → Rank) (s : Bool) (θ : Rank)
    (c : State X (Memo I)) :=
  V (old c) ∧ test s θ (r (old c)) ∧ c.slot.2.2 = false ∧ Offset a b (old c).counts c.counts

theorem watched_move {c : State X (Memo I)} (room : a+b+1 ≤ N)
    (v : watch a b V r s θ c) (l : enabled E b c u t) :
    enabled E N (old c) u (mapped E c u t) ∧
    Offset a b (go (old c).counts (mapped E c u t) (E.cmd u)) (go c.counts t (E.cmd u)) := by
  have z := offset_move room v.2.2.2 l.2
  simp only [mapped,v.2.2.1,Bool.false_eq_true,↓reduceIte]
  exact ⟨⟨l.1,z.1⟩,z.2⟩

theorem check_arrival (d : Defense E N T V) (rank : Ranked E N e T V r)
    (room : a+b+1 ≤ N) (v : V z) (h : test s θ (r z)) (bound : z.counts.1 ≤ a+b)
    (x : X) (reply : R) (zeros : ∀ f, resetMark E x u reply = some f → z.counts = fresh 0)
    (drop : resetMark E x u reply = some e → r z < θ) :
    guarantees E N e s θ (a+b+1) z.point (resetMark E x u reply) := by
  cases m : resetMark E x u reply with
  | none => exact shifted_rank d rank v h (by omega) (by omega)
  | some f =>
    have eq : (⟨z.point,z.slot,fresh 0⟩ : State X I) = z := by rw [← zeros f m]
    rw [guarantees]
    split
    · rename_i a
      subst f
      exact ⟨I,T,V,r,z.slot,d,rank,eq.symm ▸ v,by rw [eq]; exact drop m⟩
    · exact ⟨I,T,V,r,z.slot,d,rank,eq.symm ▸ v,by rw [eq]; exact h⟩

theorem stop_dest {U : Requirement X} {x y : X} {v : R}
    (d : (stop E e U).dest x u v = some y) : E.dest x u v = some y := by
  simp only [stop] at d
  split at d
  · contradiction
  · exact d

set_option maxHeartbeats 800000 in
theorem offset_defense (d : Defense E N T V) (rank : Ranked E N e T V r) (room : a+b+1 ≤ N) :
    Defense (stop E e (guarantees E N e s θ (a+b+1))) b
      (simulate E T) (watch a b V r s θ) := by
  constructor
  · intro c u t v l
    have g := watched_move (E := E) room v l
    have h := d.reply _ _ _ v.1 g.1
    let w := mapped E c u t
    let f := (ans T (old c) u w).1
    have aux : ∀ y, E.dest c.point u f = some y →
        watch a b V r s θ (nextState E (simulate E T) c u t y) ∧
        guarantees E N e s θ (a+b+1) y (resetMark E c.point u f) := by
      intro y dst
      let z := nextState E T (old c) u w y
      have q : V z := h.2 y dst
      have height := rank (old c) z (E.priority c.point u f) (resetMark E c.point u f)
        ⟨v.1,u,w,y,g.1,dst,rfl,rfl,rfl⟩
      have low := test_le height.1 v.2.1
      have le : z.counts.1 ≤ a+b := g.2.2.1.trans (Nat.add_le_add_left g.2.1 a)
      refine ⟨⟨q,low,rfl,g.2⟩,check_arrival (u := u) d rank room q low le c.point f ?_
        (fun m => test_strict (height.2 m) v.2.1)⟩
      intro j m
      change go _ _ (E.cmd u) = fresh 0
      unfold resetMark at m
      split at m
      · rename_i eq; rw [eq]; rfl
      · contradiction
    exact ⟨⟨h.1,fun y dst => (aux y dst).2⟩,fun y dst => (aux y (stop_dest dst)).1⟩
  · intro x p m path
    apply d.infinite (old ∘ x) p m
    intro i
    obtain ⟨v,u,t,y,l,dst,eq,pr,mk⟩ := path i
    refine ⟨v.1,u,mapped E (x i) u t,y,(watched_move (E := E) room v l).1,
      stop_dest dst,?_,pr,mk⟩
    rw [Function.comp_apply,eq]
    rfl

theorem segment (room : a+b+1 ≤ N)
    (smaller : ∀ U : Requirement X, Follow (stop E e U) b n K) (s : Bool) (θ : Rank) :
    SegmentGraph E n K e (fun x => Under E N e s θ x a)
      (guarantees E N e s θ (a+b+1)) := by
  obtain ⟨F,J,defend,init⟩ := smaller (guarantees E N e s θ (a+b+1))
  refine ⟨F,J,defend,?_⟩
  rintro x ⟨I,T,V,r,i,d,rank,v,h⟩
  exact init x ⟨Memo I,simulate E T,watch a b V r s θ,(i,fresh a,false),
    offset_defense d rank room,v,h,rfl,Nat.zero_le _,Nat.le_refl _,rfl⟩

end Parity
