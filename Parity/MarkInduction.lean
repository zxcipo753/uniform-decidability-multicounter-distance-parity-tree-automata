module
public import Parity.Adjacent

@[expose] public section
namespace Parity
variable {X A R B : Type} {E : Arena X A R} {N n K L h d e W j : ℕ}
  {loc : X → List B} {reg : X → ℕ}

theorem widen (p : 0 < K) (le : K ≤ L) (g : Follow E N n K) : Follow E N n L := by
  obtain ⟨T,V,s,entry⟩ := g
  let read := fun i : Fin L => (⟨i.val % K,Nat.mod_lt _ p⟩ : Fin K)
  let write := Fin.castLE le
  have back : ∀ i, read (write i) = i := fun i => Fin.ext (Nat.mod_eq_of_lt i.isLt)
  let f := fun c : State X (Fin L) => (⟨c.point,read c.slot,c.counts⟩ : State X (Fin K))
  let S : Table X A R (Fin L) := fun x i u t =>
    let r := T x (read i) u t
    (r.1,write r.2)
  have eq : ∀ c u t y, f (nextState E S c u t y) = nextState E T (f c) u t y := by
    intro c u t y
    simp only [nextState,ans,f,S,back]
  refine ⟨S,V ∘ f,⟨?_,?_⟩,?_⟩
  · intro c u t v l
    have r := s.reply (f c) u t v l
    exact ⟨r.1,fun y dst => by rw [Function.comp_apply,eq]; exact r.2 y dst⟩
  · intro c p m path
    apply s.infinite (f ∘ c) p m
    intro i
    obtain ⟨v,u,t,y,l,d,h,pr,mk⟩ := path i
    exact ⟨v,u,t,y,l,d,by rw [Function.comp_apply,h,eq]; rfl,pr,mk⟩
  · intro x w
    obtain ⟨i,g⟩ := entry x w
    exact ⟨write i,by simpa only [Function.comp_apply,f,back] using g⟩

theorem stop_levels (lev : Levels E h) (e : ℕ) (U : Requirement X) :
    Levels (stop E e U) h := by
  refine ⟨lev.1,fun x u L o eq => nested_mono ?_ (lev.2 x u L o eq)⟩
  rintro M ⟨v,z,cmd,a,b,c⟩ _
  change E.cmd u = _ at eq
  refine ⟨v,z,cmd,?_,?_,c⟩
  · funext r
    simp [stop,resetMark,eq,cmd,a,b]
  · funext r
    simp [stop,resetMark,eq,cmd,b]

def markWidth (V j K : ℕ) := (3*(2^V-1))^j * K

theorem mark_width_pos (w : 0 < W) (k : 0 < K) (j : ℕ) :
    0 < markWidth W j K ∧ markWidth W j K ≤ markWidth W (j+1) K ∧
    markWidth W (j+1) K = domainWidth (markWidth W j K) W := by
  have two : 2 ≤ 2^W := Nat.pow_le_pow_right (n := 2) (Nat.zero_lt_succ 1) w
  have t : 0 < 3*(2^W-1) := Nat.mul_pos (Nat.zero_lt_succ 2) (Nat.sub_pos_of_lt (Nat.lt_of_succ_le two))
  have eq : markWidth W (j+1) K = domainWidth (markWidth W j K) W := by
    unfold domainWidth markWidth
    rw [Nat.pow_succ',Nat.mul_assoc]
  exact ⟨Nat.mul_pos (Nat.pow_pos t) k,eq.symm ▸
    (show markWidth W j K ≤ domainWidth (markWidth W j K) W from Nat.le_mul_of_pos_left _ t),eq⟩

theorem copies_pos (w : 0 < W) (h d : ℕ) : 0 < copies h W d := by
  induction h generalizing W with
  | zero => exact Nat.zero_lt_one
  | succ h ih =>
    have q := Nat.mul_pos (Nat.succ_pos d) w
    exact Nat.mul_pos (Nat.succ_pos d) (mark_width_pos q (Nat.mul_pos (by decide : 0 < 2)
      (ih q)) (d+1)).1

def MarkRange (E : Arena X A R) (j : ℕ) :=
  ∀ x u r y, E.offer x u → E.dest x u r = some y → E.cmd u = .reset → E.mark x u r < j

def AtWidth (h : ℕ) :=
  ∀ {X A R B : Type} [Nonempty R] {E : Arena X A R} {loc : X → List B}
    {d W n N : ℕ}, ChildTree E loc → Narrow loc (fun _ => True) W → 0 < W →
    BoundedPriorities E d → BareEnds E → Levels E h → responseCap h W d n ≤ N →
    Follow E N n (copies h W d)

theorem remove_level [Nonempty R] (tree : ChildTree E loc) (width : Narrow loc (fun _ => True) W)
    (wp : 0 < W) (bd : BoundedPriorities E d) (bare : BareEnds E)
    (lev : Levels E (h+1)) (nr : NoReset E) (ind : AtWidth h)
    (room : responseCap h W d n ≤ N) : Follow E N n (2*copies h W d) := by
  have le := (response_ge wp h d n).trans room
  have pos := Nat.mul_pos (by decide : 0 < 2) (copies_pos wp h d)
  cases h with
  | zero => exact one_level_no_reset bd (fun x u o L eq => lev.2 x u L o eq) bare nr le pos
  | succ h =>
    have slices : ∀ i, i ≤ n → Nonempty (Slice E N n (copies (h+1) W d) i) := by
      intro i l
      obtain ⟨lower,ends⟩ := reduced_levels (requested E N n (i+1)) E h i n
      apply get_slice lev bare nr le l
      apply ind (loc := loc) _ width wp _ ends lower room
      · exact fun _ _ _ _ o g => tree _ _ _ _ o.1 (reduced_dest g).2
      · exact fun _ _ _ _ o g => bd _ _ _ _ o.1 (reduced_dest g).2
    obtain ⟨m,cut⟩ := threshold E N n
    obtain ⟨P⟩ := adj_patch (fun i l => Classical.choice (slices i l)) cut nr bare
    exact patch_follow P pos (fun _ g => g) (fun _ _ => trivial)

theorem mark_response [Nonempty R] (tree : ChildTree E loc)
    (width : Narrow loc (fun _ => True) W) (wp : 0 < W) (bd : BoundedPriorities E d)
    (bare : BareEnds E) (lev : Levels E (h+1)) (ind : AtWidth h)
    (registered : Registered E (j-1) reg) (limit : MarkRange E j)
    (room : markCap W j (responseCap h W d n) ≤ N) :
    Follow E N n (markWidth W j (2*copies h W d)) := by
  induction j generalizing E N with
  | zero =>
    have nr : NoReset E := fun x u r y o dst rs => Nat.not_lt_zero _ (limit x u r y o dst rs)
    simpa only [markWidth,pow_zero,one_mul] using remove_level tree width wp bd bare lev nr ind
      (show responseCap h W d n ≤ N from room)
  | succ e ih =>
    let b := markCap W e (responseCap h W d n)
    let K := markWidth W e (2*copies h W d)
    have fit : 3*W*(b+1) ≤ N := room
    have le : b ≤ N := (Nat.le_succ _).trans
      ((Nat.le_mul_of_pos_left _ (by omega : 0 < 3*W)).trans fit)
    have small : ∀ U M, b ≤ M → Follow (stop E e U) M n K := by
      intro U M m
      apply ih (E := stop E e U) (fun _ _ _ _ o g => tree _ _ _ _ o (stop_dest g))
        (fun _ _ _ _ o g => bd _ _ _ _ o (stop_dest g))
        (fun _ _ _ _ o g => bare _ _ _ _ o (stop_dest g))
        (stop_levels lev _ _) (smaller_register (e := e) registered _) _ m
      intro x u r y o g rs
      exact lt_of_le_of_ne (Nat.le_of_lt_succ (limit x u r y o (stop_dest g) rs)) (erased_mark (E := E) (U := U) g rs)
    obtain ⟨kp,inc,eq⟩ := mark_width_pos wp
      (Nat.mul_pos (by decide : 0 < 2) (copies_pos wp h d)) e
    by_cases parity : e%2 = 0
    · rw [eq]
      exact even_response tree width (register_even (e := e) registered parity) fit wp kp
        (fun U => small U b le_rfl)
    · exact widen kp inc (odd_response kp (register_odd (e := e) registered (by omega))
        (small _ N le))

end Parity
