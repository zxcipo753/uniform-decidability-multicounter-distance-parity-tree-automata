module
public import Parity.StageExtraction

@[expose] public section
namespace Parity

variable {M : Type} [Monoid M]

theorem below_self (x : M) : Below x x := ⟨1,1,by simp⟩

theorem prod_below {x : M} {u : List M} (h : x ∈ u) : Below u.prod x := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem h
  exact ⟨a.prod,b.prod,by simp [mul_assoc]⟩

-- A class is represented once by its principal ideal. The second key
-- breaks ties in size without identifying incomparable ideals.
variable [Fintype M] [DecidableEq M]

def principal (x : M) := Finset.univ.filter (fun z => ∃ a b : M, z = a * x * b)
def allClasses (M : Type) [Monoid M] [Fintype M] [DecidableEq M] :=
  Finset.univ.image (principal (M := M))

theorem mem_principal {x y : M} : x ∈ principal y ↔ Below x y := by
  simp only [principal,Finset.mem_filter,Finset.mem_univ,true_and,Below]

theorem in_classes (x : M) : principal x ∈ allClasses M :=
  Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩

def prior (index : Finset M → ℕ) (s t : Finset M) :=
  t.card < s.card ∨ (t.card = s.card ∧ index s < index t)

def earlier (index : Finset M → ℕ) (s : Finset M) :=
  (allClasses M).filter (fun t => s.card < t.card ∨ (s.card = t.card ∧ index t < index s))

def numberOf (index : Finset M → ℕ) (x : M) := (earlier index (principal x)).card

theorem prior_lt (index : Finset M → ℕ) {s t : Finset M} (mem : s ∈ allClasses M)
    (p : prior index s t) : (earlier index s).card < (earlier index t).card := by
  apply Finset.card_lt_card
  constructor
  · intro a h
    obtain ⟨ha,lt⟩ := Finset.mem_filter.mp h
    refine Finset.mem_filter.mpr ⟨ha,?_⟩
    unfold prior at p
    omega
  intro sub
  have h : s ∈ earlier index t := Finset.mem_filter.mpr ⟨mem,p⟩
  have := (Finset.mem_filter.mp (sub h)).2
  omega

theorem number_lt (index : Finset M → ℕ) (x : M) : numberOf index x < (allClasses M).card := by
  apply Finset.card_lt_card
  refine ⟨Finset.filter_subset _ _,fun h => ?_⟩
  have := (Finset.mem_filter.mp (h (in_classes x))).2
  omega

theorem class_number (index : Finset M → ℕ) (inj : Function.Injective index) (x y : M) :
    numberOf index x = numberOf index y ↔ Below x y ∧ Below y x := by
  have sub : ∀ x y : M, Below x y → principal x ⊆ principal y :=
    fun _ _ h _ z => mem_principal.mpr (j_trans (mem_principal.mp z) h)
  constructor
  · intro eq
    have same : principal x = principal y := by
      apply inj
      have a : ¬ prior index (principal x) (principal y) :=
        fun h => (prior_lt index (in_classes x) h).ne eq
      have b : ¬ prior index (principal y) (principal x) :=
        fun h => (prior_lt index (in_classes y) h).ne eq.symm
      unfold prior at *
      omega
    exact ⟨mem_principal.mp (by rw [← same]; exact mem_principal.mpr (below_self _)),
      mem_principal.mp (by rw [same]; exact mem_principal.mpr (below_self _))⟩
  rintro ⟨a,b⟩
  unfold numberOf
  rw [Finset.Subset.antisymm (sub x y a) (sub y x b)]

theorem class_descent (index : Finset M → ℕ) {x y : M} (h : Below x y) (ne : ¬ Below y x) :
    numberOf index y < numberOf index x := by
  refine prior_lt index (in_classes y) (Or.inl (Finset.card_lt_card ⟨?_,?_⟩))
  · exact fun _ m => mem_principal.mpr (j_trans (mem_principal.mp m) h)
  · exact fun z => ne (mem_principal.mp (z (mem_principal.mpr (below_self _))))

structure ClassList (M : Type) [Monoid M] (m : ℕ) where
  rank : M → ℕ
  bound : ∀ x, rank x < m
  same : ∀ x y, rank x = rank y ↔ Below x y ∧ Below y x
  later : ∀ x y, Below x y → ¬ Below y x → rank y < rank x

def orderedClasses [Encodable (Finset M)] : ClassList M (allClasses M).card :=
  ⟨numberOf Encodable.encode,number_lt _,class_number _ Encodable.encode_injective,
    fun _ _ => class_descent _⟩

noncomputable def classListOf (M : Type) [Monoid M] [Fintype M] [DecidableEq M] :
    ClassList M (allClasses M).card :=
  let id' := Fintype.equivFin (Finset M)
  let f := fun s => (id' s).val
  ⟨numberOf f,number_lt _,class_number _ (fun _ _ e => id'.injective (Fin.ext e)),
    fun _ _ => class_descent _⟩

omit [Fintype M] [DecidableEq M] in
theorem member_rank {m : ℕ} (L : ClassList M m) {x : M} {u : List M} (h : x ∈ u) :
    L.rank x ≤ L.rank u.prod := by
  by_cases g : Below x u.prod
  · exact ((L.same _ _).mpr ⟨g,prod_below h⟩).le
  exact (L.later _ _ (prod_below h) g).le

variable {Q C : Type} {r m i : ℕ} {L : ClassList (Letter Q C r) m}

def stableNumber (L : ClassList (Letter Q C r) m) (j : ℕ) :=
  ∀ x, L.rank x = j → StableAt x

theorem stable_number_iff {x : Letter Q C r} (h : L.rank x = i) :
    stableNumber L i ↔ StableAt x := by
  constructor
  · exact fun st => st x h
  intro st y eq f l u
  obtain ⟨a,b⟩ := (L.same _ _).mp (h.trans eq.symm)
  exact st f (j_trans a l) (j_trans u b)

theorem current_class {u : List (Letter Q C r)} (h : ∀ x ∈ u, i ≤ L.rank x)
    (eq : L.rank u.prod = i) : uniformClass u := by
  intro x hx
  exact ((L.same _ _).mp (le_antisymm (member_rank L hx) (eq.le.trans (h x hx)))).1

end Parity
