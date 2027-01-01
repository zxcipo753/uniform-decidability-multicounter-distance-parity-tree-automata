module
public import Parity.CounterTrace

@[expose] public section
namespace Parity

variable {M S Q O R : Type} {k d : ℕ}

def atVertex (A : TreeAut S Q O R k d) (G : Generator S M) (s : Runner O R) (l : List R) :=
  let v := location A (unfoldTree G) s l
  (memory G v.1,v.2)

def readEdge (A : TreeAut S Q O R k d) (G : Generator S M) (x : M × Q) (o : O) (r : R) :=
  A.next (G.readout x.1) x.2 o r

def arenaOf (A : TreeAut S Q O R k d) (G : Generator S M) : Rounds (M × Q) O R d :=
  ⟨(G.init,A.start),fun x o r =>
    let e := readEdge A G x o r
    ((G.advance x.1 e.1,e.2.1),e.2.2.1)⟩

theorem vertex_step (A : TreeAut S Q O R k d) (G : Generator S M) (s : Runner O R)
    (l : List R) (r : R) :
    (arenaOf A G).step (atVertex A G s l) (s l) r =
      (atVertex A G s (r :: l),(edge A (unfoldTree G) s l r).2.2.1) := rfl

def resolve (B : Rounds M O R d) (f : M → O) : List R → M
  | [] => B.init
  | r :: h => (B.step (resolve B f h) (f (resolve B f h)) r).1

theorem resolve_vertex (A : TreeAut S Q O R k d) (G : Generator S M) (f : M × Q → O)
    (l : List R) :
    resolve (arenaOf A G) f l = atVertex A G (f ∘ resolve (arenaOf A G) f) l := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    let s := f ∘ resolve (arenaOf A G) f
    change ((arenaOf A G).step (resolve (arenaOf A G) f l) (s l) r).1 = _
    rw [ih]
    rfl

def forcesEven (B : Rounds M O R d) (f : M → O) :=
  ∀ x : ℕ → M, ∀ r : ℕ → R, x 0 = B.init →
    (∀ i, x (i+1) = (B.step (x i) (f (x i)) (r i)).1) →
    Wins (fun i => (B.step (x i) (f (x i)) (r i)).2.val)

theorem vertex_policy (A : TreeAut S Q O R k d) (G : Generator S M) (s : Runner O R)
    (ok : Accept A (unfoldTree G) s) : ∃ f, forcesEven (arenaOf A G) f := by
  classical
  let B := arenaOf A G
  obtain ⟨D',⟨T,h,c,w⟩,U,g,k',z⟩ := positional (firstRule B) (d+1) True
  by_cases root : D' B.init
  · have chooseMove : ∀ x, ∃ o, D' x → ∀ r, T x (B.step x o r).2.val (B.step x o r).1 := by
      intro x
      by_cases dx : D' x
      · obtain ⟨o,ho⟩ := h _ dx
        exact ⟨o,fun _ => ho⟩
      exact ⟨s [],fun a => (dx a).elim⟩
    choose f hf using chooseMove
    refine ⟨f,fun x r init step => ?_⟩
    have mem : ∀ i, D' (x i) := by
      intro i
      induction i with
      | zero => rw [init]; exact root
      | succ i ih => rw [step]; exact c _ _ _ ih (B.step _ _ _).2.isLt (hf _ ih _)
    apply (w x _ ?_).mpr trivial
    intro i
    rw [step i]
    exact ⟨mem i,(B.step _ _ _).2.isLt,hf _ (mem i) _⟩
  · have reply : ∀ x o, ¬ D' x → ∃ r,
        U x (B.step x o r).2.val (B.step x o r).1 := by
      intro x o dx
      have a := g x dx
      unfold dual firstRule at a
      push Not at a
      exact a o
    obtain ⟨r₀,_⟩ := reply _ (s []) root
    have move : ∀ x o, ∃ r, ¬ D' x →
        U x (B.step x o r).2.val (B.step x o r).1 := by
      intro x o
      by_cases dx : D' x
      · exact ⟨r₀,fun bad => (bad dx).elim⟩
      obtain ⟨r,hr⟩ := reply x o dx
      exact ⟨r,fun _ => hr⟩
    choose a ha using move
    let L : ℕ → List R := Nat.rec [] (fun _ l => a (atVertex A G s l) (s l) :: l)
    let x := fun i => atVertex A G s (L i)
    let r := fun i => a (x i) (s (L i))
    have hist : ∀ i, past r i = L i := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih => rw [past,ih]
    have mem : ∀ i, ¬ D' (x i) := by
      intro i
      induction i with
      | zero => exact root
      | succ i ih =>
        exact k' _ _ _ ih (B.step _ _ _).2.isLt (ha (x i) (s (L i)) ih)
    exfalso
    refine (z x _ ?_).mp (ok r) trivial
    intro i
    rw [hist]
    exact ⟨mem i,(edge _ _ _ _ _).2.2.1.isLt,ha _ (s (L i)) (mem i)⟩

theorem past_rep [Nonempty R] (l : List R) : ∃ r j, past r j = l := by
  induction l using List.reverseRec with
  | nil => exact ⟨fun _ => Classical.ofNonempty,0,rfl⟩
  | append_singleton l a ih =>
    obtain ⟨r,j,rfl⟩ := ih
    let r' : ℕ → R := fun k => Nat.casesOn k a r
    refine ⟨r',j+1,?_⟩
    induction j with
    | zero => rfl
    | succ j ih => rw [past,ih,past]; rfl

abbrev WatchVertex (M Q : Type) (k d : ℕ) := M × WatchState Q k d

theorem controller_streett (A : TreeAut S Q O R k d) (G : Generator S M)
    {f : WatchVertex M Q k d → O} (ok : forcesEven (arenaOf (envAutomaton A) G) f) (j : Fin k) :
    Streett (fun x u y => u.1 = x ∧ y = ((arenaOf (envAutomaton A) G).step x (f x) u.2).1)
      (arenaOf (envAutomaton A) G).init
      (fun u : WatchVertex M Q k d × R => (readEdge A G (u.1.1,u.1.2.1) (f u.1) u.2).2.2.2 j = 1)
      (fun u => (readEdge A G (u.1.1,u.1.2.1) (f u.1) u.2).2.2.2 j = 2) := by
  intro x u start path
  let r := fun i => (u i).2
  let w := fun i => (readEdge A G ((u i).1.1,(u i).1.2.1) (f (u i).1) (r i)).2.2
  let m := fun i => (x i).2.2
  have step : ∀ i, m (i+1) = remember (m i) (w i) := by
    intro i
    unfold m w
    rw [(path i).1,(path i).2]
    rfl
  have even := ok x r start (fun i => (path i).2)
  have monitored : Wins (fun i => recColour envTest (window (m i) (w i))) := by
    have eq : w = fun i => (readEdge A G ((x i).1,(x i).2.1) (f (x i)) (r i)).2.2 := by
      funext i
      unfold w
      rw [(path i).1]
    rw [eq]
    exact even
  exact ((env_test_iff w).mp ((monitor_correct envTest step).mp monitored)).2 j

set_option maxHeartbeats 1200000 in
theorem regular_env_cap [Fintype M] [Fintype Q] [Nonempty R]
    (A : TreeAut S Q O R k d) (G : Generator S M) (h : Env A (unfoldTree G)) :
    D A (unfoldTree G) (Fintype.card (WatchVertex M Q k d)) := by
  obtain ⟨s,w,_⟩ := (watch_iff A _).mpr h
  obtain ⟨f,hf⟩ := vertex_policy _ _ _ w
  let B := arenaOf (envAutomaton A) G
  let run := resolve B f
  let σ := f ∘ run
  have loc : ∀ l, run l = atVertex (envAutomaton A) G σ l := resolve_vertex _ _ _
  have same : ∀ l, ((run l).1,(run l).2.1) = atVertex A G σ l := by
    intro l
    rw [loc,atVertex,atVertex,← watch_location A (unfoldTree G) σ l]
  have accepted : Accept A (unfoldTree G) σ := by
    intro r
    let m := fun i => (run (past r i)).2.2
    let v := fun i => (edge A (unfoldTree G) σ (past r i) (r i)).2.2
    have eq : ∀ i, v i = (readEdge A G ((run (past r i)).1,(run (past r i)).2.1)
        (f (run (past r i))) (r i)).2.2 := by
      intro i
      rw [same]
      rfl
    have step : ∀ i, m (i+1) = remember (m i) (v i) := by
      intro i
      rw [eq]
      rfl
    have even : Wins (fun i => recColour envTest (window (m i) (v i))) := by
      simp only [eq]
      exact hf (fun i => run (past r i)) r rfl (fun _ => rfl)
    exact ((env_test_iff v).mp ((monitor_correct envTest step).mp even)).1
  refine ⟨σ,accepted,fun l j => ?_⟩
  obtain ⟨r,n,rfl⟩ := past_rep l
  let x := fun i => run (past r i)
  let v := fun i => (x i,r i)
  let act := fun u : WatchVertex M Q k d × R => (readEdge A G (u.1.1,u.1.2.1) (f u.1) u.2).2.2.2 j
  refine finite_streett_cap (x := x) (v := v)
    (z := fun i => total A (unfoldTree G) σ (past r i) j) act
    (controller_streett A G hf j) (fun _ => ⟨rfl,rfl⟩) rfl ?_ n
  intro i
  change _ = updateCounter
    ((readEdge A G ((run (past r i)).1,(run (past r i)).2.1) (σ (past r i)) (r i)).2.2.2 j) _
  rw [same]
  rfl

end Parity
