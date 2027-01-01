module
public import Parity.Collapse
public import Parity.Extraction

@[expose] public section
namespace Parity

variable {S Q O R I : Type} {k d n : ℕ}
  {A : TreeAut S Q O R k d} {α : ℕ → Ann S Q O R I} {δ : ℕ → Bool} {i₀ : I}

def emit (p : Fin (d+1)) (u : Fin k → Fin 3) : Label (Fin k) (d+1) := (p.succ,u)

def privateLetter (A : TreeAut S Q O R k d) (a : Ann S Q O R I) (b : Bool) :
    Letter (Q × I) (Fin k) (d+1) :=
  ⟨fun x y l => ∃ o, let r := lookup A a x.1 x.2 o
    b = r.1.1 ∧ y.1 = r.1.2.1 ∧ y.2 = r.2 ∧ l = emit r.1.2.2.1 r.1.2.2.2⟩

def privateWord (A : TreeAut S Q O R k d) (α : ℕ → Ann S Q O R I) (δ : ℕ → Bool) :=
  fun j => privateLetter A (α j) (δ j)

theorem private_positive (j : ℕ) (x y : Q × I) (l : Label (Fin k) (d+1))
    (h : (privateWord A α δ j).edge x y l) : 0 < l.1.val := by
  obtain ⟨o,_,_,_,rfl⟩ := h
  exact Nat.succ_pos _

theorem private_correct :
    Success A i₀ n α δ ↔ AcceptFrom (privateWord A α δ) n 0 (A.start,i₀) 0 := by
  constructor
  · rintro ⟨q,i,o,v,f,g,h,steps,win⟩
    let r := fun j => lookup A (α j) (q j) (i j) (o j)
    refine ⟨fun j => (q j,i j),v,fun j => emit (r j).1.2.2.1 (r j).1.2.2.2,
      Prod.ext f g,h,fun j _ => ?_,win⟩
    obtain ⟨b,c,e,u,bd⟩ := steps j
    exact ⟨⟨o j,b,c,e,rfl⟩,u,bd⟩
  · rintro ⟨s,v,l,h,init,steps,even⟩
    have witness : ∀ j, ∃ o, let r := lookup A (α j) (s j).1 (s j).2 o
        δ j = r.1.1 ∧ (s (j+1)).1 = r.1.2.1 ∧ (s (j+1)).2 = r.2 ∧
        l j = emit r.1.2.2.1 r.1.2.2.2 := fun j => (steps j (Nat.zero_le _)).1
    choose o ho using witness
    refine ⟨fun j => (s j).1,fun j => (s j).2,o,v,congrArg Prod.fst h,congrArg Prod.snd h,
      init,fun j => ?_,?_⟩
    · obtain ⟨b,c,e,u⟩ := ho j
      obtain ⟨_,upd,bd⟩ := steps j (Nat.zero_le _)
      rw [u] at upd
      exact ⟨b,c,e,upd,bd⟩
    · apply (wins_congr 0 _).mp even
      intro j _
      rw [(ho j).2.2.2]
      rfl

theorem private_cut [Finite Q] [Finite I] {cut : ℕ → ℕ} (inc : StrictMono cut)
    {F : ℕ → Letter (Q × I) (Fin k) (d+1)} {G : ℕ → ℕ → Letter (Q × I) (Fin k) (d+1)}
    (first : ∀ a, Covers n (piece (privateWord A α δ) 0 (cut a)) (F a))
    (cover : ∀ a b, a < b → Covers n (piece (privateWord A α δ) (cut a) (cut b-cut a)) (G a b))
    (win : Success A i₀ n α δ) : LoopCut (A.start,i₀) F G :=
  covered_cut inc first cover private_positive (private_correct.mp win)

theorem extract_private {cut : ℕ → ℕ} (inc : StrictMono cut)
    {F : ℕ → Letter (Q × I) (Fin k) (d+1)} {G : ℕ → ℕ → Letter (Q × I) (Fin k) (d+1)}
    {m c : ℕ} (first : ∀ a, Realizes ((m+1)*c) (piece (privateWord A α δ) 0 (cut a)) (F a))
    (real : ∀ a b, a < b → Realizes c (piece (privateWord A α δ) (cut a) (cut b-cut a)) (G a b))
    (loop : LoopCut (A.start,i₀) F G) : Success A i₀ (2*(m+1)*c) α δ := by
  obtain ⟨q,u,a,mono,entry,groups⟩ := loop
  exact private_correct.mpr (realized_cut (inc.comp mono) (first (a 0))
    (fun j => real _ _ (mono (Nat.lt_succ_self j))) entry groups)

end Parity
