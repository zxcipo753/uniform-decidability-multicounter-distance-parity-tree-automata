module
public import Parity.Boundary

@[expose] public section
namespace Parity

variable {X A R B : Type} {E : Arena X A R} {e N n K L w b c : ℕ}
  {G : Gauge X} {α : Rank} {D : X → Prop} {loc : X → List B}

theorem wire_regions [Nonempty R] {p : List B → Option Rank} (tree : ChildTree E loc)
    (room : ∀ v, Room G (bundle loc D v) w b (b+c) α (p v))
    (step : ∀ v a, Change G (bundle loc D (a :: v)) b (b+c) (p v) (p (a :: v)))
    (parts : ∀ z : Lane α, Nonempty (Patch E n (bandWidth L K z)
      (laneTerms G D (p ∘ loc) e b c z))) :
    Nonempty (Patch E n (2*L+3*K) (domainTerms G α (b+c+c+c) D)) := by
  have valid : ∀ x β, (p ∘ loc) x = some β → β < α := by
    intro x β h
    have q := room (loc x)
    rw [show p (loc x) = some β from h,Room] at q
    exact q.1
  have fits : ∀ x (z : Lane α) i, occupied G D (p ∘ loc) b c x z →
      i < bandWidth L K z → bandCode L K z i < 2*L+3*K := by
    intro x z i _ a
    cases z <;> simp only [bandWidth,bandCode] at * <;> omega
  have transfer : ∀ x (z : Lane α) y m, occupied G D (p ∘ loc) b c x z →
      (∃ u r, E.offer x u ∧ E.dest x u r = some y) →
      (laneTerms G D (p ∘ loc) e b c z).give y m →
      G.r y (offset (b+c+c+c) m) < α ∧ (D y → HandOff G D (p ∘ loc) e b c z y m) := by
    rintro x z y m a ⟨u,r,o,d⟩ g
    obtain ⟨j,h⟩ := tree x u r y o d
    refine ⟨(band_limits a g).1,fun dy => boundary (U := bundle loc D (loc y)) a g dy
      ⟨rfl,dy⟩ valid ?_⟩
    simp only [Function.comp_apply,h]
    exact step _ _
  let W : Wiring E (domainTerms G α (b+c+c+c) D) (2*L+3*K) (Lane α) :=
    ⟨laneTerms G D (p ∘ loc) e b c,bandWidth L K,occupied G D (p ∘ loc) b c,
      bandCode L K,bandMajor,bandMinor,fits,fun _ _ _ _ _ => lane_unique,
      fun x s => lane_start G e b c s.1 s.2 (valid x),transfer⟩
  exact assemble W parts

def domainWidth (K w : ℕ) := 3*(2^w-1)*K

theorem width_step (K w : ℕ) :
    domainWidth K (w+1) = 2*domainWidth K w + 3*K := by
  have u : 3*(2^(w+1)-1) = 2*(3*(2^w-1))+3 := by
    have : 0 < 2^w := Nat.pow_pos (by decide)
    rw [Nat.pow_succ]
    omega
  unfold domainWidth
  rw [u,Nat.add_mul,Nat.mul_assoc]

theorem domain_response [Nonempty R] (tree : ChildTree E loc)
    (repr : Represents G E N e) (small : ∀ U, Follow (stop E e U) b n K)
    (bound : Narrow loc D w) (le : α ≤ G.α) (room : 3*w*(b+1) ≤ N) :
    Nonempty (Patch E n (domainWidth K w) (domainTerms G α (3*w*(b+1)) D)) := by
  induction w generalizing D α with
  | zero =>
    refine ⟨⟨fun _ _ _ => False,fun _ _ _ _ _ _ _ => False,fun _ _ _ h => h.elim,
      ?_,fun _ _ _ _ _ => ⟨Classical.ofNonempty,0,fun _ h => h.elim⟩,
      fun _ _ _ _ p => (p 0).elim⟩⟩
    intro x h
    have k := Set.ncard_pos (s := bundle loc D (loc x)) (bound _).1 |>.mpr ⟨x,rfl,h.1⟩
    exact ((bound _).2.not_gt k).elim
  | succ w ih =>
    let a := 3*w*(b+1)
    let c := b+1
    have off : 3*(w+1)*(b+1) = a+c+c+c := by
      unfold a c
      rw [Nat.mul_succ 3 w,Nat.add_mul,Nat.succ_mul 2]
      omega
    rw [off] at room
    rw [width_step,off]
    obtain ⟨p,valid,next⟩ := phases G (b := a) (h := a+c) (by omega) α bound
    obtain ⟨g,z,y⟩ := thin_regions (c := c) bound valid
    apply wire_regions (e := e) tree valid next
    intro tag
    cases tag with
    | waiting =>
      exact band_patch (a := a+c+c) (s := true) repr (by omega) small le (by simp)
    | small => exact ih g le (by change a ≤ N; omega)
    | above => exact ih z le (by change a ≤ N; omega)
    | primary β =>
      have t := β.property.trans_le le
      exact band_patch (a := a) (s := false) repr (by unfold c at *; omega) small t.le (fun _ => t)
    | later β =>
      have t := β.property.trans_le le
      exact band_patch (a := a+c) (s := false) repr (by unfold c at *; omega) small t.le (fun _ => t)
    | below β => exact ih (y _) (β.property.le.trans le) (by change a ≤ N; omega)

theorem even_response [Nonempty R] (tree : ChildTree E loc)
    (width : Narrow loc (fun _ => True) w) (top : TopEven E e)
    (room : 3*w*(b+1) ≤ N) (wp : 0 < w) (kp : 0 < K)
    (small : ∀ U, Follow (stop E e U) b n K) :
    Follow E N n (domainWidth K w) := by
  obtain ⟨G,repr⟩ := gauge_exists top N
  obtain ⟨P⟩ := domain_response tree repr small width le_rfl room
  have pos : 0 < domainWidth K w := by
    have p := Nat.pow_le_pow_right (n := 2) (by decide) wp
    exact Nat.mul_pos (Nat.mul_pos (by decide) (by have : 2 ≤ 2^w := p; omega)) kp
  exact patch_follow P pos (fun x h => ⟨trivial,repr.2.2 x h⟩) (fun _ _ => trivial)

end Parity
