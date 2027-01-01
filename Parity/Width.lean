module
public import Parity.Segment

@[expose] public section
namespace Parity

variable {X A R I : Type} {E : Arena X A R} {N b n a e K : ℕ}
  {T : Table X A R I} {V : State X I → Prop}
  {s : Bool} {θ : Rank} {x y : X} {u : A} {t : Bool} {z : R}

theorem cut_mono (h : Under E N e s θ x a) (ab : a ≤ b) : Under E N e s θ x b := by
  obtain ⟨I,T,V,r,i,d,rank,v,le⟩ := h
  exact ⟨Memo I,simulate E T,aligned N V,r ∘ old,(i,fresh a,false),aligned_defense d,
    fun _ _ _ _ g => rank _ _ _ _ (map_extension g),⟨v,ab,le_rfl⟩,le⟩

theorem minimum_height (top : TopEven E e) (d : Defender E N x (fresh a)) :
    ∃ γ : Rank, ∀ s θ, Under E N e s θ x a ↔ test s θ γ := by
  let heights : Set Rank := {γ | Under E N e false γ x a}
  have nonempty : heights.Nonempty := by
    obtain ⟨I,T,V,i,h,v⟩ := d
    obtain ⟨r,hr⟩ := defense_rank h top
    exact ⟨r ⟨x,i,fresh a⟩,I,T,V,r,i,h,hr,v,le_rfl⟩
  obtain ⟨γ,hγ,minimal⟩ := wellFounded_lt.has_min heights nonempty
  refine ⟨γ,fun s θ => ⟨?_,?_⟩⟩
  · rintro ⟨I,T,V,r,i,h,hr,v,le⟩
    exact test_le (le_of_not_gt (minimal _ ⟨I,T,V,r,i,h,hr,v,le_rfl⟩)) le
  · intro le
    obtain ⟨I,T,V,r,i,h,hr,v,u⟩ := hγ
    exact ⟨I,T,V,r,i,h,hr,v,test_le u le⟩

theorem marked_zero (h : resetMark E x u z = some e) (v : Counts) (t : Bool) :
    go v t (E.cmd u) = fresh 0 := by
  unfold resetMark at h
  split at h
  · rename_i eq; rw [eq]; rfl
  · contradiction

def restartTest (E : Arena X A R) (N e : ℕ) : Requirement X :=
  fun y m => m = some e → Defender E N y (fresh 0)

theorem stop_winning (win : Defender E N x (fresh 0)) (e : ℕ) :
    Defender (stop E e (restartTest E N e)) N x (fresh 0) := by
  obtain ⟨I,T,V,i,h,v⟩ := win
  refine ⟨I,T,V,i,⟨?_,?_⟩,v⟩
  · intro c u t w legal
    have r := h.reply c u t w legal
    refine ⟨⟨r.1,?_⟩,fun y d => r.2 y (stop_dest d)⟩
    intro y d m
    refine ⟨I,T,V,(ans T c u t).2,h,?_⟩
    have k := r.2 y d
    rw [nextState,marked_zero m] at k
    exact k
  · intro x p m path
    apply h.infinite x p m
    intro j
    obtain ⟨w,u,t,y,l,d,eq,pr,mk⟩ := path j
    exact ⟨w,u,t,y,l,stop_dest d,eq,pr,mk⟩

def route (E : Arena X A R) (e : ℕ) (T : Table X A R I) (entry : X → I) : Table X A R I :=
  fun x i u t =>
    let r := T x i u t
    if resetMark E x u r.1 = some e then
      (r.1,Option.elim (E.dest x u r.1) r.2 entry)
    else r

theorem same_reply (E : Arena X A R) (e : ℕ) (T : Table X A R I) (entry : X → I)
    (c : State X I) (u : A) (t : Bool) :
    (ans (route E e T entry) c u t).1 = (ans T c u t).1 := by
  simp only [ans,route]
  split <;> rfl

theorem route_safe {entry : X → I} (h : Defense (stop E e (restartTest E N e)) n T V)
    (init : ∀ x, Defender E N x (fresh 0) → V ⟨x,entry x,fresh 0⟩)
    (c : State X I) (u : A) (t : Bool) (v : V c) (l : enabled E n c u t) :
    E.ok c.point u (ans (route E e T entry) c u t).1 ∧
    ∀ y, E.dest c.point u (ans (route E e T entry) c u t).1 = some y →
      V (nextState E (route E e T entry) c u t y) := by
  have r := h.reply _ _ _ v l
  rw [same_reply]
  refine ⟨r.1.1,fun y dst => ?_⟩
  by_cases mk : resetMark E c.point u (ans T c u t).1 = some e
  · have eq : nextState E (route E e T entry) c u t y = ⟨y,entry y,fresh 0⟩ := by
      rw [nextState,marked_zero mk]
      simp only [ans] at mk dst
      simp [ans,route,mk,dst]
    rw [eq]
    exact init y (r.1.2 y dst mk)
  · have eq : ans (route E e T entry) c u t = ans T c u t := by
      simp only [ans] at mk
      simp [ans,route,mk]
    rw [nextState,eq]
    apply r.2 y
    simp [stop,mk,dst]

theorem unmarked_edge {c z : State X I} {p : ℕ} {m : Option ℕ} {entry : X → I}
    {U : Requirement X} (h : Edge E n (route E e T entry) V c z p m) (no : m ≠ some e) :
    Edge (stop E e U) n T V c z p m := by
  obtain ⟨v,u,t,y,l,dst,eq,pr,mk⟩ := h
  rw [same_reply] at dst pr mk
  rw [mk] at no
  have same : ans (route E e T entry) c u t = ans T c u t := by
    simp only [ans] at no
    simp [ans,route,no]
  rw [nextState,same] at eq
  exact ⟨v,u,t,y,l,by simp [stop,no,dst],eq,pr,mk⟩

def TopOdd (E : Arena X A R) (e : ℕ) :=
  ∀ (x : ℕ → X) (u : ℕ → A) (v : ℕ → R),
    (∀ i, E.offer (x i) (u i) ∧ E.dest (x i) (u i) (v i) = some (x (i+1))) →
    Often (fun i => resetMark E (x i) (u i) (v i) = some e) →
    ¬ Wins (fun i => E.priority (x i) (u i) (v i))

theorem odd_response (pos : 0 < K) (top : TopOdd E e)
    (smaller : Follow (stop E e (restartTest E N e)) N n K) : Follow E N n K := by
  classical
  obtain ⟨T,V,h,init⟩ := smaller
  have slots : ∀ x, ∃ i, Defender E N x (fresh 0) → V ⟨x,i,fresh 0⟩ := by
    intro x
    by_cases w : Defender E N x (fresh 0)
    · obtain ⟨i,z⟩ := init x (stop_winning w e)
      exact ⟨i,fun _ => z⟩
    · exact ⟨⟨0,pos⟩,fun g => (w g).elim⟩
  choose entry hv using slots
  refine ⟨route E e T entry,V,⟨route_safe h hv,?_⟩,fun x d => ⟨_,hv x d⟩⟩
  intro x p m path win
  by_cases freq : Often (fun j => m j = some e)
  · choose u t y g dst eq pr mk using fun i => (path i).2
    have loss := top (fun i => (x i).point) u
      (fun i => (ans (route E e T entry) (x i) (u i) (t i)).1)
      (fun i => ⟨(g i).1,by rw [dst,eq]; rfl⟩) (by
        intro j
        obtain ⟨i,l,h'⟩ := freq j
        exact ⟨i,l,(mk i).symm.trans h'⟩)
    exact loss ((funext pr) ▸ win)
  · obtain ⟨a,last⟩ := no_often freq
    apply h.infinite (fun j => x (a+j)) (fun j => p (a+j)) (fun j => m (a+j))
    · exact fun j => unmarked_edge (path (a+j)) (last _ (by omega))
    · exact (wins_tail (p := p) a (fun i hi => by rw [Nat.add_sub_of_le hi])).mp win

end Parity
