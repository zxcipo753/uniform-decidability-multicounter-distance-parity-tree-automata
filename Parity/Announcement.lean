module
public import Parity.TreeGame

@[expose] public section
namespace Parity

abbrev Cells (Q O R I : Type) := Q → I → O → R × I
abbrev Ann (S Q O R I : Type) := S × Cells Q O R I
abbrev Builder (S Q O R I : Type) := Tree (Ann S Q O R I)
abbrev Inspector (S Q O R I : Type) := List (Ann S Q O R I) → Bool

variable {S Q O R I : Type} {k d n : ℕ}
  {A : TreeAut S Q O R k d} {B : Builder S Q O R I} {i₀ : I}

def inputTree (B : Builder S Q O R I) : Tree S := fun h => (B h).1

def letters (B : Builder S Q O R I) (δ : ℕ → Bool) (j : ℕ) := B (past δ j)

def lookup (A : TreeAut S Q O R k d) (a : Ann S Q O R I) (q : Q) (i : I) (o : O) :=
  let r := a.2 q i o
  (A.next a.1 q o r.1,r.2)

-- All nondeterministic choices are inside the predicate on a complete outcome.
def Success (A : TreeAut S Q O R k d) (i₀ : I) (n : ℕ)
    (α : ℕ → Ann S Q O R I) (δ : ℕ → Bool) :=
  ∃ (q : ℕ → Q) (i : ℕ → I) (o : ℕ → O) (v : ℕ → Values k),
    q 0 = A.start ∧ i 0 = i₀ ∧ v 0 = 0 ∧
    (∀ j, let r := lookup A (α j) (q j) (i j) (o j)
          δ j = r.1.1 ∧ q (j+1) = r.1.2.1 ∧ i (j+1) = r.2 ∧
          v (j+1) = vector r.1.2.2.2 (v j) ∧ ∀ c, v j c ≤ n) ∧
    Wins (fun j => (lookup A (α j) (q j) (i j) (o j)).1.2.2.1.val)

def traceState (A : TreeAut S Q O R k d) (B : Builder S Q O R I)
    (i₀ : I) (s : Runner O R) : ℕ → List R × I
  | 0 => ([],i₀)
  | j+1 =>
    let h := traceState A B i₀ s j
    let x := location A (inputTree B) s h.1
    let r := (B x.1).2 x.2 h.2 (s h.1)
    (r.1 :: h.1,r.2)

theorem trace_runner (win : D A (inputTree B) n) (i₀ : I) :
    ∃ δ, Success A i₀ n (letters B δ) δ := by
  obtain ⟨s,even,cost⟩ := win
  let t := inputTree B
  let u := traceState A B i₀ s
  let x := fun j => location A t s (u j).1
  let rep := fun j => (B (x j).1).2 (x j).2 (u j).2 (s (u j).1)
  let r := fun j => (rep j).1
  let δ := fun j => (edge A t s (u j).1 (r j)).1
  have hist : ∀ j, past r j = (u j).1 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [past,ih]; rfl
  have branch : ∀ j, past δ j = (x j).1 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [past,ih]; rfl
  have eq : ∀ j, letters B δ j = B (x j).1 := fun j => congrArg B (branch j)
  refine ⟨δ,fun j => (x j).2,fun j => (u j).2,fun j => s (u j).1,
    fun j => total A t s (u j).1,rfl,rfl,rfl,?_,?_⟩
  · intro j
    rw [eq]
    exact ⟨rfl,rfl,rfl,rfl,cost _⟩
  · have p := even r
    simp only [hist] at p
    simp only [eq]
    exact p

-- The direction chosen at round j uses only announcements through round j.
def follows (B : Builder S Q O R I) (σ : Inspector S Q O R I) (δ : ℕ → Bool) :=
  ∀ j, δ j = σ (past (letters B δ) (j+1))

def J (A : TreeAut S Q O R k d) (i₀ : I) (n : ℕ) :=
  ∃ σ : Inspector S Q O R I, ∀ B δ, follows B σ δ → Success A i₀ n (letters B δ) δ

def Refutes (A : TreeAut S Q O R k d) (i₀ : I) (n : ℕ) (B : Builder S Q O R I) :=
  ∀ δ, ¬ Success A i₀ n (letters B δ) δ

def publicPlay (B : Builder S Q O R I) (σ : Inspector S Q O R I) :
    ℕ → List Bool × List (Ann S Q O R I)
  | 0 => ([],[])
  | j+1 =>
    let h := publicPlay B σ j
    let l := B h.1 :: h.2
    (σ l :: h.1,l)

theorem compatible (B : Builder S Q O R I) (σ : Inspector S Q O R I) : ∃ δ, follows B σ δ := by
  let h := publicPlay B σ
  let δ := fun j => σ (B (h j).1 :: (h j).2)
  have path : ∀ j, past δ j = (h j).1 ∧ past (letters B δ) j = (h j).2 := by
    intro j
    induction j with
    | zero => exact ⟨rfl,rfl⟩
    | succ j ih =>
      simp only [past,ih.1,ih.2]
      rw [letters,ih.1]
      exact ⟨rfl,rfl⟩
  exact ⟨δ,fun j => by rw [(path (j+1)).2]; rfl⟩

theorem inspector_excludes (win : J A i₀ n) (B : Builder S Q O R I) :
    ¬ Refutes A i₀ n B := by
  obtain ⟨σ,w⟩ := win
  obtain ⟨δ,h⟩ := compatible B σ
  exact fun g => g δ (w B δ h)

def Universal (A : TreeAut S Q O R k d) (n : ℕ) := ∀ t, D A t n

def Compression (A : TreeAut S Q O R k d) (i₀ : I) (n m : ℕ) :=
  ∀ t, ¬ D A t m → ∃ B, inputTree B = t ∧ Refutes A i₀ n B

theorem announcement {m : ℕ} (det : J A i₀ n ∨ ∃ B, Refutes A i₀ n B)
    (comp : Compression A i₀ n m) :
    (Universal A n → J A i₀ n) ∧ (J A i₀ n → Universal A m) := by
  constructor
  · intro all
    rcases det with win|⟨B,loss⟩
    · exact win
    obtain ⟨δ,p⟩ := trace_runner (all (inputTree B)) i₀
    exact False.elim (loss δ p)
  · intro win t
    by_contra fail
    obtain ⟨B,_,loss⟩ := comp t fail
    exact inspector_excludes win B loss

structure Generator (L M : Type) where
  init : M
  readout : M → L
  advance : M → Bool → M

def memory {M L : Type} (G : Generator L M) : List Bool → M
  | [] => G.init
  | b::h => G.advance (memory G h) b

def unfoldTree {M L : Type} (G : Generator L M) : Tree L := G.readout ∘ memory G

def eraseTables {M : Type} (G : Generator (Ann S Q O R I) M) : Generator S M :=
  ⟨G.init,Prod.fst ∘ G.readout,G.advance⟩

theorem regular_witness {M : Type} (G : Generator (Ann S Q O R I) M)
    (loss : Refutes A i₀ n (unfoldTree G)) : ¬ D A (unfoldTree (eraseTables G)) n := by
  have eq : unfoldTree (eraseTables G) = inputTree (unfoldTree G) := by
    have z : ∀ h, memory (eraseTables G) h = memory G h := by
      intro h
      induction h with
      | nil => rfl
      | cons b h ih => rw [memory,ih]; rfl
    funext h
    simp [inputTree,unfoldTree,z,eraseTables] at *
  rw [eq]
  intro win
  obtain ⟨δ,p⟩ := trace_runner win i₀
  exact loss δ p

end Parity
