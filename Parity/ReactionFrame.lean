module
public import Parity.PublicContinuation
public import Parity.RightQualitative

@[expose] public section
namespace Parity
variable {A X Q C S : Type} {r m : ℕ}

theorem past_equal (u v : ℕ → X) (n : ℕ) (same : ∀ i < n, u i = v i) :
    past u n = past v n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [past,past,same n (by omega),ih (fun i l => same i (by omega))]

theorem feedback (F : (ℕ → X) → ℕ → X) (init : ℕ → X)
    (causal : ∀ u v i, (∀ j < i, u j = v j) → F u i = F v i) : ∃ u, u = F u := by
  let w : ℕ → ℕ → X := Nat.rec init (fun _ => F)
  have stable : ∀ i n, i < n → w n i = w (i+1) i := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      rintro (_|n) l
      · omega
      exact causal (w n) (w i) i (fun j hj =>
        (ih j hj n (by omega)).trans (ih j hj i hj).symm)
  refine ⟨fun i => w (i+1) i,funext fun i => ?_⟩
  exact causal (w i) _ i (fun j l => stable j i l)

abbrev Reaction (Q C : Type) (r m : ℕ) := Bool × ChoiceRow (Letter Q C r) m
abbrev History (Q C : Type) (r m : ℕ) := List (Reaction Q C r m)
abbrev PublicTree (A Q C : Type) (r m : ℕ) := History Q C r m → A

variable [DecidableEq (Letter Q C r)] {L : ClassList (Letter Q C r) m}

def entryOK (L : ClassList (Letter Q C r) m) (a : Letter Q C r)
    (s : Device (Letter Q C r) m) (v : ChoiceRow (Letter Q C r) m) :=
  (∀ j : Fin m, j.val = 0 → v.2 j = a) ∧ rowLegal L s v

def validPublic (L : ClassList (Letter Q C r) m) (letter : A → Bool → Letter Q C r)
    (f : PublicTree A Q C r m) (u : ℕ → Reaction Q C r m) :=
  ∀ i, entryOK L (letter (f (past u i)) (u i).1) (deviceAt (Prod.snd ∘ u) i) (u i).2

def shown (L : ClassList (Letter Q C r) m) : History Q C r m → Fin m
  | [] => ⟨_,L.bound 1⟩
  | v::_ => v.2.1

def atHistory (h : History Q C r m) :=
  storeInput (fun _ => testsFor []) (fun s v => advanceDevice s v.2) h

theorem history_device (u : ℕ → Reaction Q C r m) (i : ℕ) :
    atHistory (past u i) = deviceAt (Prod.snd ∘ u) i := by
  induction i with
  | zero => rfl
  | succ i ih => change advanceDevice (atHistory (past u i)) _ = _; rw [ih]; rfl

def reactionFrame (L : ClassList (Letter Q C r) m) (label : A → S)
    (letter : A → Bool → Letter Q C r) (f : PublicTree A Q C r m) :
    PublicFrame S (History Q C r m) (Fin m) :=
  ⟨[],label ∘ f,shown L,fun h b k =>
    ∃ v, k = (b,v)::h ∧ entryOK L (letter (f h) b) (atHistory h) v⟩

theorem reaction_child {label : A → S} {letter : A → Bool → Letter Q C r}
    {f : PublicTree A Q C r m} {u : ℕ → Reaction Q C r m}
    (h : validPublic L letter f u) (i : ℕ) :
    (reactionFrame L label letter f).child (past u i) (u i).1 (past u (i+1)) :=
  ⟨(u i).2,rfl,by rw [history_device]; exact h i⟩

theorem reaction_path {label : A → S} {letter : A → Bool → Letter Q C r}
    {f : PublicTree A Q C r m} {x : ℕ → History Q C r m} {b : ℕ → Bool}
    (init : x 0 = []) (path : ∀ i, (reactionFrame L label letter f).child (x i) (b i) (x (i+1))) :
    ∃ u, x = past u ∧ (∀ i, (u i).1 = b i) ∧ validPublic L letter f u := by
  choose v eq h using path
  let u := fun i => (b i,v i)
  have e : x = past u := by
    funext i
    induction i with
    | zero => exact init
    | succ i ih => rw [eq,ih]; rfl
  subst x
  exact ⟨u,rfl,fun _ => rfl,fun i => by rw [← history_device]; exact h i⟩

theorem public_extension [Fintype Q] [Fintype C] (label : A → S)
    (letter : A → Bool → Letter Q C r) (f : PublicTree A Q C r m) :
    extendPublic (reactionFrame L label letter f) (stableNumber L) m Fin.val := by
  intro x init path n
  choose b hb using path
  obtain ⟨u,rfl,_,ok⟩ := reaction_path init hb
  obtain ⟨F,prior,causal,correct⟩ := public_continuation (L := L) (a := n)
    (v := Prod.snd ∘ u) (fun i _ => (ok i).2)
  let word := fun v : ℕ → Reaction Q C r m => fun i => letter (f (past v i)) (u i).1
  let g := fun v : ℕ → Reaction Q C r m => fun i => ((u i).1,F (word v) i)
  obtain ⟨v,fix⟩ := feedback g u (by
    intro a c i same
    refine Prod.ext rfl (causal _ _ i ?_)
    intro j l _
    unfold word
    rw [past_equal a c j (fun k hk => same k (by omega))])
  have dir : ∀ i, (v i).1 = (u i).1 := fun i => by rw [congrFun fix i]
  have rows : Prod.snd ∘ v = F (word v) := funext fun i => congrArg Prod.snd (congrFun fix i)
  have agree : ∀ i < n, v i = u i := fun i l => (congrFun fix i).trans
    (Prod.ext rfl (prior _ i l))
  have legal : validPublic L letter f v := by
    intro i
    constructor
    · rw [dir]
      by_cases l : i < n
      · rw [past_equal v u i (fun j e => agree j (by omega)),agree i l]
        exact (ok i).1
      exact fun j e => (congrArg (fun a => a.2 j) (congrFun rows i)).trans
        ((correct _).1 i (by omega) j e)
    change rowLegal L _ ((Prod.snd ∘ v) i)
    rw [rows]
    exact (correct _).2.1 i
  refine ⟨past v,fun i l => past_equal _ _ i (fun j e => agree j (by omega)),
    fun i => ⟨_,reaction_child legal i⟩,?_⟩
  change StageFair (depthAt (Prod.snd ∘ v)) (stableNumber L) m
  rw [rows]
  exact (correct _).2.2

end Parity
