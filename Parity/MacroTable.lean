module
public import Parity.UnaryTables

@[expose] public section
namespace Parity

variable {S Q O R I J : Type} {k d n : ℕ}
  {A : TreeAut S Q O R k d} {t : Tree S} {T : SerialTable Q O R I k}
  {V : SerialState Q I k → Prop} {r : SerialState Q I k → Fin (d+1) → Rank}

def mainSite (h : List Bool) (q : Q) (o : OrderMap k) := idleSite (expandAddr k h) q o

def batch (A : TreeAut S Q O R k d) (t : Tree S) (T : SerialTable Q O R I k)
    (h : List Bool) (q : Q) (s : OrderMap k × I) (u : O) : R × (OrderMap k × I) :=
  let a := micro T (mainSite h q s.1) s.2 u
  let e := A.next (t h) q u a.1
  (a.1,flush T u e.2.1 (some e.1 :: expandAddr k h) s.1 a.2 (actions e.2.2.2)
    (actions_length _).le)

def entryState (h : List Bool) (q : Q) (s : OrderMap k × I) (v : Counts) :
    SerialState Q I k := ⟨mainSite h q s.1,s.2,v⟩

theorem batch_valid (hk : 0 < k) (g : Defense (serialArena A t) n T V)
    (check : Checks A t n T V r) (h : List Bool) (q : Q) (s : OrderMap k × I) (u : O)
    (v : Counts) (z : Values k) (valid : V (entryState h q s v)) (low : Lower z s.1 (consD v))
    (before : ∀ i, z i ≤ n) :
    let a := batch A t T h q s u
    let e := A.next (t h) q u a.1
    (∀ i, vector e.2.2.2 z i ≤ n) →
      ∃ w, let y := entryState (e.1 :: h) e.2.1 a.2 w
           V y ∧ Lower (vector e.2.2.2 z) a.2.1 (consD w) ∧
             Progress e.2.2.1.val (r (entryState h q s v)) (r y) := by
  intro a e bound
  let x := mainSite h q s.1
  let ans := micro T x s.2 u
  have first := quiet_step hk g check x s.2 u v z valid low before
  have eq : dispatch A t x u ans.1 =
      (⟨some e.1 :: expandAddr k h,e.2.1,s.1,actions e.2.2.2,(actions_length _).le⟩,e.2.2.1.val) := by
    simp only [dispatch,x,mainSite,idleSite,addr_inverse]
    rfl
  change V ⟨(dispatch A t x u ans.1).1,ans.2,_⟩ ∧ _ ∧
    Progress (dispatch A t x u ans.1).2 _ _ at first
  rw [eq] at first
  have beh := actions_behavior (u := e.2.2.2) (v := z) (n := n)
  obtain ⟨w,endV,endL,rank⟩ := flush_valid hk g check e.2.1 u (actions e.2.2.2)
    (actions_length _).le (some e.1 :: expandAddr k h) s.1 ans.2 _ z first.1 first.2.1
      (beh.2 before bound)
  rw [beh.1] at endL
  have size : fillAddr (actions e.2.2.2).length (some e.1 :: expandAddr k h) =
      expandAddr k (e.1 :: h) := by rw [actions_length]; rfl
  rw [size] at endV rank
  refine ⟨w,endV,endL,fun j even le => ?_⟩
  have head := first.2.2 j even le
  exact ⟨(rank j even).trans head.1,fun a => (rank j even).trans_lt (head.2 a)⟩

theorem progress_stream {D : Type} (p : ℕ → ℕ) (r : ℕ → D → Fin (d+1) → Rank)
    (U : ℕ → D → Prop) (init : ∃ z, U 0 z) (bound : ∀ j, p j < d+1)
    (step : ∀ i z, U i z → ∃ w, U (i+1) w ∧ Progress (p i) (r i z) (r (i+1) w)) :
    ¬ Wins p := by
  obtain ⟨z,start⟩ := init
  let Y := fun i => {v // U i v}
  have next : ∀ i (v : Y i), ∃ w : Y (i+1), Progress (p i) (r i v.val) (r (i+1) w.val) := by
    intro i v
    obtain ⟨w,a,b⟩ := step i _ v.property
    exact ⟨⟨w,a⟩,b⟩
  choose f g using next
  let a := fun i => Nat.rec (motive := Y) ⟨z,start⟩ f i
  exact progress_loses (fun i => r i (a i).val) bound (fun i => g i (a i))

theorem batch_builder (hk : 0 < k) (g : Defense (serialArena A t) n T V) (i : I)
    (root : V (entryState [] A.start (initialOrder k,i) (fresh 0)))
    (write : OrderMap k × I → J) (read : J → OrderMap k × I)
    (back : ∀ a, read (write a) = a) (j₀ : J) :
    ∃ B, inputTree B = t ∧ Refutes A j₀ n B := by
  obtain ⟨r,check⟩ := table_checks g
  let pick : List Bool → J → OrderMap k × I := fun h j =>
    if h = [] then (initialOrder k,i) else read j
  let B : Builder S Q O R J := fun h => (t h,fun q j u =>
    let a := batch A t T h q (pick h j) u
    (a.1,write a.2))
  refine ⟨B,rfl,?_⟩
  rintro δ ⟨q,j,u,z,init,_,zero,steps,even⟩
  let h := past δ
  let s := fun l => pick (h l) (j l)
  let a := fun l => batch A t T (h l) (q l) (s l) (u l)
  let e := fun l => A.next (t (h l)) (q l) (u l) (a l).1
  let x := fun l v => entryState (h l) (q l) (s l) v
  let U := fun l v => V (x l v) ∧ Lower (z l) (s l).1 (consD v)
  have cost : ∀ l b, z l b ≤ n := fun l => (steps l).2.2.2.2
  apply progress_stream (fun l => (e l).2.2.1.val) (fun l v => r (x l v)) U _
    (fun l => (e l).2.2.1.isLt) _ even
  · refine ⟨fresh 0,?_,?_⟩
    · change V (entryState [] (q 0) (initialOrder k,i) (fresh 0))
      rw [init]; exact root
    · have zs : consD (fresh 0) = 0 := by funext b; cases b <;> rfl
      rw [zero,zs]; exact fun _ => le_rfl
  · intro l v ok
    have eq : h (l+1) = (e l).1 :: h l := congrArg (fun b => b :: h l) (steps l).1
    have qs : q (l+1) = (e l).2.1 := (steps l).2.1
    have js : j (l+1) = write (a l).2 := (steps l).2.2.1
    have vs : z (l+1) = vector (e l).2.2.2 (z l) := (steps l).2.2.2.1
    have ss : s (l+1) = (a l).2 := by simp [s,js,pick,eq,back]
    have bd := cost (l+1)
    rw [vs] at bd
    obtain ⟨w,next,low,p⟩ := batch_valid hk g check (h l) (q l) (s l) (u l) v (z l)
      ok.1 ok.2 (cost l) bd
    refine ⟨w,?_,?_⟩
    · change V (entryState (h (l+1)) (q (l+1)) (s (l+1)) w) ∧
        Lower (z (l+1)) (s (l+1)).1 (consD w)
      rw [eq,qs,ss,vs]
      exact ⟨next,low⟩
    · simp only [x,eq,qs,ss]
      exact p

end Parity
