module
public import Parity.ListMonitor

@[expose] public section
namespace Parity

abbrev Block (M : Type) := M × List M
variable {M : Type} {Q C : Type} {r n k : ℕ}

def dataOf (u : List (Block M)) := (u.map Prod.snd).flatten
def summaries (u : List (Block M)) := u.map Prod.fst

theorem data_append (u v : List (Block M)) :
    dataOf (u++v) = dataOf u ++ dataOf v := by simp [dataOf]

theorem data_flatten (xs : List (List (Block M))) :
    dataOf xs.flatten = (xs.map dataOf).flatten := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.flatten_cons,data_append,ih,List.map_cons]

theorem restore_blocks {u : List (Block M)} {xs : List (List M)}
    (h : summaries u = xs.flatten) :
    ∃ vs : List (List (Block M)), u = vs.flatten ∧ vs.map summaries = xs := by
  induction xs generalizing u with
  | nil =>
    simp [summaries] at h
    exact ⟨[],h,rfl⟩
  | cons x xs ih =>
    obtain ⟨v,w,rfl,a,b⟩ := List.map_eq_append_iff.mp h
    obtain ⟨vs,rfl,rfl⟩ := ih b
    exact ⟨v::vs,rfl,by rw [List.map_cons,show summaries v = x from a]⟩

variable {u : List (Block (Letter Q C r))} {x f y : Letter Q C r}

def CoveredList (n : ℕ) (u : List (Block (Letter Q C r))) :=
  ∀ b ∈ u, Covers n b.2 b.1

def RealList (n : ℕ) (u : List (Block (Letter Q C r))) :=
  ∀ b ∈ u, Realizes n b.2 b.1

theorem total_cover (h : CoveredList n u) : Covers n (dataOf u) (summaries u).prod := by
  induction u with
  | nil =>
    intro p a q b l path
    cases path
    exact ⟨rfl,rfl⟩
  | cons a u ih =>
    exact product_covers (h a (by simp)) (ih (fun z m => h z (by simp [m])))

theorem total_real (h : RealList n u) : Realizes (u.length*n) (dataOf u) (summaries u).prod := by
  induction u with
  | nil =>
    rintro p _ _ ⟨rfl,rfl⟩
    exact ⟨0,.nil (fun _ => Nat.zero_le _)⟩
  | cons a u ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact product_realizes (h a (by simp)) (ih (fun z m => h z (by simp [m])))

-- The covering policy uses long factorizations, whose boundaries need
-- not be part of the finite event supplied to the next stage.
theorem emission_covers [Fintype Q] [Fintype C] (ff : f*f = f) (h : CoveredList n u)
    (parts : Factors x f y (summaries u) (Fintype.card Q * (n+1)^Fintype.card C + 2)) :
    Covers n (dataOf u) (x * sharp good f * y) := by
  obtain ⟨a,e,xs,eq,ax,ey,long,each⟩ := parts
  obtain ⟨w,E,rfl,w1,e1⟩ := List.map_eq_append_iff.mp eq
  obtain ⟨A,B,rfl,a1,b1⟩ := List.map_eq_append_iff.mp w1
  obtain ⟨vs,rfl,rfl⟩ := restore_blocks b1
  have left : Covers n (dataOf A) x := by
    rw [← ax,← a1]
    exact total_cover (u := A) (fun z m => h z (by simp [m]))
  have right : Covers n (dataOf E) y := by
    rw [← ey,← e1]
    exact total_cover (u := E) (fun z m => h z (by simp [m]))
  rw [data_append,data_append,data_flatten]
  apply product_covers _ right
  apply product_covers left
  apply sharp_covers ff
  · intro W hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    have eq' := (each _ (List.mem_map.mpr ⟨v,hv,rfl⟩)).1
    rw [← eq']
    exact total_cover (fun z m => h z (List.mem_append_left _
      (List.mem_append_right _ (List.mem_flatten.mpr ⟨v,hv,m⟩))))
  · simpa using long

-- Any positive online test suffices for realization. Even a long list of
-- middle factors can be read as three groups with the same product.
set_option maxHeartbeats 1000000 in
theorem emission_realizes [DecidableEq (Letter Q C r)] (h : RealList n u)
    (testOK : recognizes (listTest x f y) (summaries u)) (size : u.length ≤ k) :
    Realizes (3*k*n) (dataOf u) (x * sharp good f * y) := by
  obtain ⟨a,b,c,d,e,eq,hx,hy,hb,_,hc,_,hd,_⟩ := (list_test_correct ..).mp testOK
  obtain ⟨w,E,rfl,w1,e1⟩ := List.map_eq_append_iff.mp eq
  obtain ⟨v,D,rfl,v1,d1⟩ := List.map_eq_append_iff.mp w1
  obtain ⟨z,C',rfl,z1,c1⟩ := List.map_eq_append_iff.mp v1
  obtain ⟨A,B,rfl,a1,b1⟩ := List.map_eq_append_iff.mp z1
  let L := B.length + C'.length + D.length
  have first : Realizes (A.length*n) (dataOf A) x := by
    rw [← hx,← a1]
    exact total_real (u := A) (fun z m => h z (by simp [m]))
  have last : Realizes (E.length*n) (dataOf E) y := by
    rw [← hy,← e1]
    exact total_real (u := E) (fun z m => h z (by simp [m]))
  have rb : Realizes (L*n) (dataOf B) f := by
    rw [← hb,← b1]
    exact realizes_mono (total_real (u := B) (fun z m => h z (by simp [m])))
      (Nat.mul_le_mul_right n (by unfold L; omega))
  have rc : Realizes (L*n) (dataOf C') f := by
    rw [← hc,← c1]
    exact realizes_mono (total_real (u := C') (fun z m => h z (by simp [m])))
      (Nat.mul_le_mul_right n (by unfold L; omega))
  have rd : Realizes (L*n) (dataOf D) f := by
    rw [← hd,← d1]
    exact realizes_mono (total_real (u := D) (fun z m => h z (by simp [m])))
      (Nat.mul_le_mul_right n (by unfold L; omega))
  have mid := sharp_realizes [dataOf C'] (by simp) rb rd (by simpa)
  have cost : A.length*n + 3*(L*n) + E.length*n ≤ 3*k*n := by
    rw [← Nat.mul_assoc,← Nat.add_mul,← Nat.add_mul]
    apply Nat.mul_le_mul_right
    simp only [List.length_append] at size
    unfold L
    omega
  simpa only [data_append,List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc]
    using realizes_mono (product_realizes (product_realizes first mid) last) cost

theorem later_class [Finite Q] [Finite C] (ff : f*f = f)
    (unstable : ¬ StableAt f) (x y : Letter Q C r) :
    Below (x * sharp good f * y) f ∧ ¬ Below f (x * sharp good f * y) := by
  have ne : sharp good f ≠ f := by
    intro eq
    exact unstable (fun g fg gf gg => (stable_class good ff gg fg gf).mp eq)
  have drop := sharp_drop ff ne
  have sub : Below (x * sharp good f * y) (sharp good f) := ⟨x,y,rfl⟩
  exact ⟨j_trans sub drop.1,fun back => drop.2 (j_trans back sub)⟩

end Parity
