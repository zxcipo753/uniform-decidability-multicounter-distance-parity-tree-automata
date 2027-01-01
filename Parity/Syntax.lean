module
public import Parity.FiniteTurn
public import Parity.TreeSolver

@[expose] public section
namespace Parity

abbrev Instruction (Q : Type) (k d : ℕ) := Bool × Q × Fin (d+1) × (Fin k → Fin 3)
abbrev Leaf (Q : Type) (k d : ℕ) := Instruction Q k d ⊕ Bool

-- Binary join and meet use ask true and ask false. A Boolean leaf is
-- the constant formula. Each occurrence has its own path in the syntax.
structure PositiveAut (S Q : Type) (k d : ℕ) where
  start : Q
  formula : S → Q → Turn (Leaf Q k d)

variable {S Q Z : Type} {k d n : ℕ}

theorem force_mono (t : Turn Z) {u v : Z → Prop} (le : ∀ z, u z → v z) :
    forceTurn true u t → forceTurn true v t := by
  intro h0
  obtain ⟨a,h⟩ := (turn_minimax t u le_rfl).1.mp h0
  exact (turn_minimax t v le_rfl).1.mpr ⟨a,fun b => le _ (h b)⟩

abbrev SyntaxNode (Q : Type) (k n : ℕ) := AtNode (Q ⊕ Bool) k n

def expand (A : PositiveAut S Q k d) (s : S) : Q ⊕ Bool → Turn (Leaf Q k d)
  | .inl q => A.formula s q
  | .inr b => .done (.inr b)

def bring : Leaf Q k d → Instruction (Q ⊕ Bool) k (d+1)
  | .inl (a,q,p,u) => (a,.inl q,p.castSucc,u)
  | .inr b => (false,.inr b,
      if b then ⟨0,Nat.zero_lt_succ (d+1)⟩ else ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ d)⟩,
      fun _ => ⟨0,Nat.zero_lt_succ 2⟩)

def land (x : SyntaxNode Q k n) (z : Leaf Q k d) : SyntaxNode Q k n :=
  ((bring z).1 :: x.1,childState x.2.2 (bring z))

def allow (x : SyntaxNode Q k n) (T : ℕ → SyntaxNode Q k n → Prop) (z : Leaf Q k d) :=
  (∀ i, costAfter x.2.2 (bring z) i ≤ n) ∧ T (bring z).2.2.1.val (land x z)

def nativeLeaf (x : SyntaxNode Q k n) (T : ℕ → SyntaxNode Q k n → Prop) : Leaf Q k d → Prop
  | .inl e => allow x T (.inl e : Leaf Q k d)
  | .inr b => b = true

-- No loops for constants in the semantics. True ends a play immediately
-- and false is unavailable. T records the allowed priority and successor pairs.
def formulaRule (A : PositiveAut S Q k d) (t : Tree S) (n : ℕ) : Rule (SyntaxNode Q k n) :=
  fun x T => forceTurn true (nativeLeaf x T) (expand A (t x.1) x.2.1)

def formulaWin (A : PositiveAut S Q k d) (t : Tree S) (n : ℕ) :=
  ∃ U, U ([],Sum.inl A.start,pack n 0) ∧ Region (formulaRule A t n) (d+2) True U

theorem idle_arrival (x : SyntaxNode Q k n) (b : Bool) :
    ∀ i, costAfter x.2.2 (bring (.inr b : Leaf Q k d)) i ≤ n := by
  intro i
  exact Nat.le_of_lt_succ (x.2.2 i).isLt

variable [Fintype S] [Fintype Q]

def formulaSize (A : PositiveAut S Q k d) :=
  Finset.univ.sup fun p : S × (Q ⊕ Bool) => span (expand A p.1 p.2)

def normalize (A : PositiveAut S Q k d) :
    TreeAut S (Q ⊕ Bool) (TurnPlan (formulaSize A)) (TurnPlan (formulaSize A)) k (d+1) :=
  ⟨.inl A.start,fun s q a b => bring (playTurn (expand A s q) a b)⟩

theorem normalized_rule (A : PositiveAut S Q k d) (t : Tree S) (n : ℕ) :
    sideRule (normalize A) t n true =
      fun x T => forceTurn true (allow x T) (expand A (t x.1) x.2.1) := by
  funext x T
  apply propext
  have le : span (expand A (t x.1) x.2.1) ≤ formulaSize A :=
    Finset.le_sup (f := fun p : S × (Q ⊕ Bool) => span (expand A p.1 p.2))
      (Finset.mem_univ (t x.1,x.2.1))
  rw [(turn_minimax _ _ le).1]
  simp only [sideRule,↓reduceIte,dual,blockRule]
  push Not
  rfl

theorem formula_forward (A : PositiveAut S Q k d) (t : Tree S) (n : ℕ)
    (h : formulaWin A t n) : D (normalize A) t n := by
  obtain ⟨U,root,T,ok,cl,good⟩ := h
  let V := fun x : SyntaxNode Q k n => U x ∨ x.2.1 = .inr true
  let F : Policy (SyntaxNode Q k n) := fun x p y =>
    (x.2.1 ≠ .inr true ∧ U x ∧ T x p y) ∨ (p = 0 ∧ y.2.1 = .inr true)
  apply ((controls_iff true).mp _).mpr rfl
  refine ⟨V,Or.inl root, F,?_,?_,?_⟩
  · rw [normalized_rule]
    intro x hx
    have sink : allow x (F x) (.inr true : Leaf Q k d) :=
      ⟨idle_arrival x true,Or.inr ⟨rfl,rfl⟩⟩
    by_cases eq : x.2.1 = .inr true
    · rw [eq]
      exact sink
    have ux := hx.resolve_right eq
    refine force_mono _ ?_ (ok _ ux)
    rintro (e|b) hz
    · exact ⟨hz.1,Or.inl ⟨eq,ux,hz.2⟩⟩
    · change b = true at hz
      subst b; exact sink
  · rintro x p y _ lt (⟨_,ux,hxy⟩|⟨_,hy⟩)
    · exact Or.inl (cl _ _ _ ux lt hxy)
    · exact Or.inr hy
  intro x p path
  refine iff_of_true ?_ rfl
  by_cases hit : ∃ i, (x i).2.1 = .inr true
  · obtain ⟨i,e⟩ := hit
    have tailEq : ∀ j ≥ i, (x j).2.1 = .inr true ∧ p j = 0 := by
      intro j l
      induction j, l using Nat.le_induction with
      | base => exact ⟨e,((path i).2.2.resolve_left (fun z => z.1 e)).1⟩
      | succ j _ ih =>
        have z := ((path j).2.2.resolve_left (fun z => z.1 ih.1)).2
        exact ⟨z,((path _).2.2.resolve_left (fun a => a.1 z)).1⟩
    exact ⟨0,rfl,⟨i,fun j l => (tailEq j l).2.le⟩,
      fun j => ⟨max i j,le_max_right _ _,(tailEq _ (le_max_left _ _)).2⟩⟩
  apply (good x p _).mpr trivial
  intro i
  have z := (path i).2.2.resolve_right (fun a => hit ⟨_,a.2⟩)
  exact ⟨z.2.1,(path i).2.1,z.2.2⟩

theorem formula_backward (A : PositiveAut S Q k d) (t : Tree S) (n : ℕ)
    (h : D (normalize A) t n) : formulaWin A t n := by
  obtain ⟨U,root,T,ok,cl,good⟩ := (controls_iff true).mpr
    (show D (normalize A) t n ↔ true = true from iff_of_true h rfl)
  rw [normalized_rule] at ok
  have reject : ∀ x, U x → x.2.1 ≠ .inr false := by
    intro x ux eq
    let run := fun i => Nat.rec (motive := fun _ => SyntaxNode Q k n) x
      (fun _ y => land y (.inr false : Leaf Q k d)) i
    have facts : ∀ i, U (run i) ∧ (run i).2.1 = .inr false ∧ T (run i) 1 (run (i+1)) := by
      intro i
      have step : ∀ j, U (run j) → (run j).2.1 = .inr false → T (run j) 1 (run (j+1)) := by
        intro j a b
        have z := ok _ a
        dsimp only at z
        rw [b] at z
        exact z.2
      induction i with
      | zero => exact ⟨ux,eq,step 0 ux eq⟩
      | succ i ih =>
        have a := cl _ _ _ ih.1 (show 1 < d+2 by omega) ih.2.2
        exact ⟨a,rfl,step (i+1) a rfl⟩
    obtain ⟨p,e,pk⟩ := (good run (fun _ => 1)
      (fun i => ⟨(facts i).1,by change 1 < d+2; omega,(facts i).2.2⟩)).mpr rfl
    have q : p = 1 := peak_unique pk ⟨⟨0,fun _ _ => le_rfl⟩,fun i => ⟨i,le_rfl,rfl⟩⟩
    omega
  refine ⟨U,root,T,?_,cl,fun x p w => iff_of_true ((good x p w).mpr rfl) trivial⟩
  intro x ux
  refine force_mono _ ?_ (ok x ux)
  rintro (e|(_|_)) hz
  · exact hz
  · exact (reject _ (cl _ _ _ ux (bring _).2.2.1.isLt hz.2) rfl).elim
  · rfl

theorem normalize_exact (A : PositiveAut S Q k d) (t : Tree S) (n : ℕ) :
    formulaWin A t n ↔ D (normalize A) t n :=
  ⟨formula_forward A t n,formula_backward A t n⟩

end Parity
