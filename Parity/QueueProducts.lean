module
public import Parity.Trigger
public import Parity.StreamCut
public import Parity.CounterTrace

@[expose] public section
namespace Parity

variable {M : Type} [Monoid M] {i j : ℕ}

def uniformClass (u : List M) := ∀ a ∈ u, Below a u.prod

def seqOf (u : List M) (i : ℕ) := u[i]?.getD 1

theorem interval_take (u : List M) (hi : i ≤ u.length) :
    interval (seqOf u) 0 i = (u.take i).prod := by
  induction i with
  | zero => simp [interval]
  | succ i ih =>
    rw [interval,ite_eq_left (Nat.zero_le i),ih (by omega),List.take_succ_eq_append_getElem hi]
    rw [List.prod_append,List.prod_singleton,seqOf,List.getElem?_eq_getElem hi]
    rfl

theorem interval_full (u : List M) : interval (seqOf u) 0 u.length = u.prod := by
  rw [interval_take u le_rfl,List.take_length]

theorem in_class_seq {u : List M} (h : uniformClass u) : InClass (seqOf u) u.length := by
  intro i hi
  rw [interval_full,seqOf,List.getElem?_eq_getElem hi]
  exact h _ (List.getElem_mem hi)

def portion (x : ℕ → M) := spanWord (fun i => [x i])

omit [Monoid M] in
theorem portion_size (x : ℕ → M) (le : i ≤ j) : (portion x i j).length = j - i := by
  induction j,le using Nat.le_induction with
  | base => simp [portion,span_empty]
  | succ j le ih =>
    unfold portion at *
    simp only [spanWord,le,↓reduceIte,List.length_append,ih,List.length_cons,List.length_nil]
    omega

theorem portion_prod (x : ℕ → M) (le : i ≤ j) : (portion x i j).prod = interval x i j := by
  induction j,le using Nat.le_induction with
  | base => simp [portion,span_empty,empty_interval]
  | succ j le ih =>
    unfold portion at *
    simp [spanWord,interval,le,ih]

theorem portion_take (u : List M) (le : i ≤ u.length) : portion (seqOf u) 0 i = u.take i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    unfold portion at *
    rw [spanWord,ite_eq_left (Nat.zero_le i),ih (by omega),List.take_succ_eq_append_getElem le]
    simp [seqOf,List.getElem?_eq_getElem le]

theorem factor_chain {x : ℕ → M} {a : ℕ → ℕ} {f : M} {r : ℕ}
    (h : ∀ j < r, a j < a (j+1) ∧ interval x (a j) (a (j+1)) = f) :
    a 0 ≤ a r ∧ ∃ xs : List (List M), portion x (a 0) (a r) = xs.flatten ∧
      r = xs.length ∧ ∀ v ∈ xs, v.prod = f ∧ v ≠ [] := by
  induction r with
  | zero => exact ⟨le_rfl,[],by simp [portion,span_empty],rfl,by simp⟩
  | succ r ih =>
    obtain ⟨le,xs,e,n,g⟩ := ih (fun j l => h j (by omega))
    obtain ⟨lt,w⟩ := h r (by omega)
    let v := portion x (a r) (a (r+1))
    have eq : portion x (a 0) (a (r+1)) = portion x (a 0) (a r) ++ v :=
      span_split _ le lt.le
    refine ⟨le.trans lt.le,xs ++ [v],by simp [eq,e],by simp [n],?_⟩
    intro u m
    rcases List.mem_append.mp m with old|new
    · exact g _ old
    obtain rfl := List.mem_singleton.mp new
    refine ⟨(portion_prod x lt.le).trans w,?_⟩
    intro empty
    have len := portion_size x lt.le
    change v.length = _ at len
    rw [empty,List.length_nil] at len
    omega

theorem queue_trigger [Finite M] {u : List M} {r : ℕ} (same : uniformClass u) (pos : 0 < r)
    (long : Nat.card M ^ 2 * r + 2 ≤ u.length) :
    ∃ x f y, f*f = f ∧ Below f u.prod ∧ Below u.prod f ∧ Factors x f y u r := by
  obtain ⟨a,f,_,lt,steps,ff,lo,hi⟩ := shortening_trigger (in_class_seq same) pos long
  obtain ⟨le,xs,e,n,g⟩ := factor_chain steps
  rw [interval_full] at lo hi
  let x := seqOf u
  refine ⟨_,f,_,ff,lo,hi,portion x 0 (a 0),portion x (a r) u.length,xs,?_,rfl,rfl,n.le,g⟩
  have whole : portion x 0 u.length = u := (portion_take u le_rfl).trans List.take_length
  have eq : portion x 0 u.length = portion x 0 (a r) ++ portion x (a r) u.length :=
    span_split _ (Nat.zero_le _) lt.le
  have mid : portion x 0 (a r) = portion x 0 (a 0) ++ portion x (a 0) (a r) :=
    span_split _ (Nat.zero_le _) le
  exact whole.symm.trans (by rw [eq,mid,← e])

variable {Q C : Type} {r n : ℕ} {u : List (Block (Letter Q C r))}

def contents (u : List (Block M)) (i : ℕ) := (u[i]?.getD (1,[])).2

theorem contents_take (u : List (Block M)) (le : i ≤ u.length) :
    spanWord (contents u) 0 i = dataOf (u.take i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [spanWord,ite_eq_left (Nat.zero_le i),ih (by omega),
      List.take_succ_eq_append_getElem le,data_append]
    simp [contents,List.getElem?_eq_getElem le,dataOf]

theorem stable_queue [Finite Q] [Finite C] (same : uniformClass (summaries u))
    (st : StableAt (summaries u).prod) (h : RealList n u) :
    Realizes (5 ^ (Nat.card (Letter Q C r) ^ 2) * n) (dataOf u) (summaries u).prod := by
  by_cases empty : u = []
  · subst u
    exact realizes_mono (total_real h) (by simp)
  have len : (summaries u).length = u.length := by simp [summaries]
  have pos : 0 < (summaries u).length := len.symm ▸ List.length_pos_iff.mpr empty
  have full := interval_full (summaries u)
  have one : ∀ j < (summaries u).length,
      Realizes n (contents u j) (seqOf (summaries u) j) := by
    intro j hj
    have lt := hj.trans_eq len
    rw [contents,seqOf,List.getElem?_eq_getElem lt,List.getElem?_eq_getElem hj]
    simpa [summaries] using h _ (List.getElem_mem lt)
  have a := stable_cuts (in_class_seq same) (full.symm ▸ st) one pos le_rfl
  rw [full,len,contents_take u le_rfl,List.take_length] at a
  exact a

theorem stable_factor [Finite Q] [Finite C] (same : uniformClass (summaries u))
    (st : StableAt (summaries u).prod) (h : RealList n u)
    {a v b : List (Block (Letter Q C r))} (eq : u = a ++ v ++ b) :
    Realizes (5 ^ (Nat.card (Letter Q C r) ^ 2) * n) (dataOf v) (summaries v).prod := by
  subst u
  have real : RealList n v := fun z m => h z (by simp [m])
  by_cases empty : v = []
  · subst v
    exact realizes_mono (total_real real) (by simp)
  let w := a ++ v ++ b
  have down : Below (summaries w).prod (summaries v).prod :=
    ⟨(summaries a).prod,(summaries b).prod,by simp [w,summaries,mul_assoc]⟩
  have first : uniformClass (summaries v) := by
    intro z m
    exact j_trans (same z (by simp [summaries] at m ⊢; tauto)) down
  obtain ⟨z,m⟩ := List.exists_mem_of_ne_nil (summaries v) (by simpa [summaries])
  obtain ⟨p,q,e⟩ := List.append_of_mem m
  have up : Below (summaries v).prod (summaries w).prod :=
    j_trans (y := z) ⟨p.prod,q.prod,by rw [e]; simp [mul_assoc]⟩
      (same z (by simp [summaries] at m ⊢; tauto))
  exact stable_queue first (fun f l g => st f (j_trans down l) (j_trans g up)) real

end Parity
