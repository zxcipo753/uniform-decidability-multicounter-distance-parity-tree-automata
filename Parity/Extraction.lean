module
public import Parity.Splice

@[expose] public section
namespace Parity

variable {Q C : Type} {r n m c : ℕ} {w : ℕ → Letter Q C r}
  {p q : Q} {u : Label C r}

def loopOK (u : Label C r) := good u ∧ 0 < u.1.val ∧ (u.1.val-1)%2 = 0

theorem realized_cut {cut : ℕ → ℕ} (inc : StrictMono cut)
    {start : Letter Q C r} {loops : ℕ → Letter Q C r}
    (first : Realizes ((m+1)*c) (piece w 0 (cut 0)) start)
    (all : ∀ j, Realizes c (piece w (cut j) (cut (j+1)-cut j)) (loops j))
    (entry : start.edge p q u)
    (groups : ∀ j, ∃ v, (loops j).edge q q v ∧ loopOK v) :
    AcceptFrom w (2*(m+1)*c) 0 p 0 := by
  let B := (m+1)*c
  have cb : c ≤ B := Nat.le_mul_of_pos_left c (Nat.succ_pos _)
  obtain ⟨x,t⟩ := first p q u entry
  choose v edge ok using groups
  let Safe := {z : C → ℕ // ∀ a, z a ≤ B}
  have more : ∀ j, ∀ z : Safe, ∃ y : Safe,
      Travel (2*B) (piece w (cut j) (cut (j+1)-cut j)) q z.val q y.val (v j) := by
    intro j z
    obtain ⟨y,h,b⟩ := good_block (edge j) (ok j).1 (realizes_mono (all j) cb) z.property
    exact ⟨⟨y,b⟩,h⟩
  choose next path using more
  let seq := fun j => Nat.rec (motive := fun _ => Safe) ⟨x,travel_end t⟩ next j
  have suffix := splice (w := w) (q := q) (v := fun j => (seq j).val) (u := v) inc
    (fun j => path j (seq j)) (fun j => (ok j).2.1) (fun j => (ok j).2.2)
  rw [Nat.mul_assoc]
  exact prepend_piece (raise_bound t (show B ≤ 2*B by omega)) (by rw [Nat.zero_add]; exact suffix)

theorem often_value {D : Type} [Finite D] (x : ℕ → D) : ∃ v, Often (fun j => x j = v) := by
  let _ := Fintype.ofFinite D
  let g := Fintype.equivFin D
  obtain ⟨_,_,hit⟩ := finite_peak (p := fun i => (g (x i)).val) (Fintype.card D)
    ⟨0,fun i _ => (g (x i)).isLt.le⟩
  obtain ⟨a,_,ha⟩ := hit 0
  refine ⟨x a,fun j => ?_⟩
  obtain ⟨b,hb,e⟩ := hit j
  exact ⟨b,hb,g.injective (Fin.ext (e.trans ha.symm))⟩

theorem read_piece {s : ℕ → Q} {v : ℕ → C → ℕ} {l : ℕ → Label C r}
    (run : ∀ j, AtStep w n s v l j) (a len : ℕ) :
    ∃ u, Travel n (piece w a len) (s a) (v a) (s (a+len)) (v (a+len)) u ∧
      ∀ m : ℕ, (u.1.val ≤ m ↔ ∀ i, a ≤ i → i < a+len → (l i).1.val ≤ m) := by
  induction len generalizing a with
  | zero => exact ⟨⊥,.nil (run a).2.2,fun m =>
      ⟨by intros; omega,fun _ => Nat.zero_le _⟩⟩
  | succ len ih =>
    obtain ⟨u,t,h⟩ := ih (a+1)
    rw [show a+1+len = a+len.succ by omega, (run a).2.1] at t
    refine ⟨l a ⊔ u,.cons (run a).2.2 (run a).1 t,fun m => ?_⟩
    change max (l a).1.val u.1.val ≤ m ↔ _
    rw [max_le_iff,h]
    constructor
    · rintro ⟨f,g⟩ i e b
      rcases e.eq_or_lt with rfl|lt
      · exact f
      · exact g i lt (by omega)
    · exact fun f => ⟨f a le_rfl (by omega),fun i a b => f i (by omega) (by omega)⟩

-- Summaries of the prefix and arbitrary groups of consecutive arrivals.
def LoopCut (p : Q) (F : ℕ → Letter Q C r) (G : ℕ → ℕ → Letter Q C r) :=
  ∃ (q : Q) (u : Label C r) (a : ℕ → ℕ), StrictMono a ∧ (F (a 0)).edge p q u ∧
    ∀ j, ∃ v, (G (a j) (a (j+1))).edge q q v ∧ loopOK v

set_option maxHeartbeats 800000 in
theorem covered_cut [Finite Q] [Finite C] {cut : ℕ → ℕ} (inc : StrictMono cut)
    {F : ℕ → Letter Q C r} {G : ℕ → ℕ → Letter Q C r}
    (first : ∀ a, Covers n (piece w 0 (cut a)) (F a))
    (cover : ∀ a b, a < b → Covers n (piece w (cut a) (cut b-cut a)) (G a b))
    (positive : ∀ j x y u, (w j).edge x y u → 0 < u.1.val)
    (win : AcceptFrom w n 0 p 0) : LoopCut p F G := by
  obtain ⟨s,v,l,init,zero,all,m,even,⟨b,bd⟩,hit⟩ := win
  have run := fun j => all j (Nat.zero_le _)
  let index := fun i => ((s (cut i),fun c => (⟨v (cut i) c,Nat.lt_succ_of_le
    ((run (cut i)).2.2 c)⟩ : Fin (n+1))) : Boundary Q C n)
  obtain ⟨z,visits⟩ := often_value index
  obtain ⟨i,ib,iz⟩ := visits b
  have step : ∀ j, ∃ k, j < k ∧ index k = z ∧
      ∃ t, cut j ≤ t ∧ t < cut k ∧ (l t).1.val-1 = m := by
    intro j
    obtain ⟨t,lo,e⟩ := hit (cut j)
    obtain ⟨k,hk,hz⟩ := visits (t+1)
    exact ⟨k,(inc.id_le j).trans_lt (lo.trans_lt (show t < k from hk)),hz,t,lo,hk.trans (inc.id_le k),e⟩
  choose next properties using step
  let a := fun j => Nat.rec (motive := fun _ => ℕ) i (fun _ => next) j
  have mono : StrictMono a := strictMono_nat_of_lt_succ (fun j => (properties (a j)).1)
  have eq : ∀ j, index (a j) = z := by
    rintro (_|j)
    · exact iz
    · exact (properties (a j)).2.1
  have state : ∀ j, s (cut (a j)) = z.1 := fun j => congrArg Prod.fst (eq j)
  have counter : ∀ j, v (cut (a j)) = fun c => (z.2 c).val := fun j => funext fun c =>
    congrArg (fun t : Boundary Q C n => (t.2 c).val) (eq j)
  obtain ⟨u,t,_⟩ := read_piece run 0 (cut (a 0))
  rw [Nat.zero_add,init,state] at t
  refine ⟨z.1,u,a,mono,first _ _ _ _ _ _ t,?_⟩
  intro j
  have lt : a j < a (j+1) := mono (Nat.lt_succ_self j)
  obtain ⟨u,path,limits⟩ := read_piece run (cut (a j)) (cut (a (j+1))-cut (a j))
  simp only [Nat.add_sub_of_le (inc lt).le,state,counter] at path
  simp only [Nat.add_sub_of_le (inc lt).le] at limits
  refine ⟨u,cover _ _ lt _ _ _ _ _ path,closed_good path,?_⟩
  have le : u.1.val ≤ m+1 := (limits _).mpr (by
    intro k lo _
    have j0 : i ≤ a j := mono.monotone (Nat.zero_le j)
    have h : (l k).1.val-1 ≤ m := bd k (ib.trans (j0.trans ((inc.id_le _).trans lo)))
    omega)
  obtain ⟨k,lo,hi,pk⟩ := (properties (a j)).2.2
  have kl := (limits u.1.val).mp le_rfl k lo hi
  have kp := positive k _ _ _ (run k).1
  exact ⟨by omega,by rw [show u.1.val-1 = m by omega]; exact even⟩

end Parity
