module
public import Parity.CaseAnalysis
@[expose] public section
namespace Parity
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 65536

variable {k : ℕ} {B D : Type} [Primcodable B] [Primcodable D]

structure BlockLabels (G : ℕ → RegBlock k) (B : Type) [Primcodable B] where
  chart : ∀ n, Book (G n).Ctrl B
  keys : Primrec (fun n => (chart n).keys)
  init : Primrec (fun n => (chart n).key (G n).entry)
  run : ∀ {I C : Type} [Primcodable C] {c : I → C} (n : I → ℕ),
    Via c n → ∀ (x : ∀ i, (G (n i)).Ctrl) (z : Flags k),
    Via c (fun i => (chart (n i)).key (x i)) →
    Via c (fun i => let s := (G (n i)).run (x i) z
                    ((chart (n i)).opt.key s.1,s.2))

def fixedLabels (G : RegBlock k) [Primcodable G.Ctrl] :
    BlockLabels (fun _ => G) G.Ctrl := by
  let := G.finite
  refine ⟨fun _ => Book.const _,.const _,.const _,?_⟩
  intro I C _ c n _ x z h
  exact h.finite (fun q => ((Book.const G.Ctrl).opt.key (G.run q z).1,(G.run q z).2))

def fillNum (k : ℕ) : (n : ℕ) → (fillCell (k := k) 2 n).Ctrl → ℕ
  | 0,_ => 0
  | n+1,.inl q => fillNum k n q
  | n+1,.inr _ => n+1

theorem fill_info (k n : ℕ) :
    Function.Injective (fillNum k n) ∧
    (∀ u, u < n+1 ↔ ∃ q, fillNum k n q = u) ∧
    fillNum k n (fillCell 2 n).entry = 0 ∧
    ∀ q z, let e := (fillCell (k := k) 2 n).run q z
           (e.1.map (fillNum k n), e.2) =
           (if fillNum k n q < n then some (fillNum k n q+1) else none,
            if fillNum k n q = 0 then 0 else fun i => if i.val = 2 then 1 else 0) := by
  induction n with
  | zero =>
    refine ⟨fun x y _ => @Subsingleton.elim Unit _ x y,fun u => ?_,rfl,fun q z => rfl⟩
    exact ⟨fun l => ⟨(),by rw [show u = 0 by omega]; rfl⟩,by rintro ⟨q,rfl⟩; exact Nat.zero_lt_one⟩
  | succ n ih =>
    obtain ⟨inj,ran,init,run⟩ := ih
    have bd (q) := (ran _).mpr ⟨q,rfl⟩
    refine ⟨?_,?_,init,?_⟩
    · rintro (x|x) (y|y) h
      · exact congrArg Sum.inl (inj h)
      · exact ((bd x).ne h).elim
      · exact ((bd y).ne h.symm).elim
      · exact congrArg Sum.inr (@Subsingleton.elim Unit _ x y)
    · intro u
      constructor
      · intro e
        by_cases l : u < n+1
        · obtain ⟨q,rfl⟩ := (ran u).mp l
          exact ⟨.inl q,rfl⟩
        exact ⟨.inr (),show n+1 = u by omega⟩
      rintro ⟨q|q,rfl⟩
      · exact Nat.lt_succ_of_lt (bd q)
      exact Nat.lt_succ_self _
    rintro (q|q) z
    · have h := run q z
      dsimp only at h
      have op := congrArg Prod.snd h
      have go := congrArg Prod.fst h
      dsimp only at op go
      change (Option.map (fillNum k (n+1)) (((fillCell (k := k) 2 n).run q z).1.elim
        (some (.inr ())) (fun j => some (.inl j))),((fillCell (k := k) 2 n).run q z).2) =
        (if fillNum k n q < n+1 then some (fillNum k n q+1) else none,_)
      rw [op,ite_eq_left (bd q)]
      congr 1
      cases e : ((fillCell (k := k) 2 n).run q z).1 <;> rw [e] at go <;> split at go
      · contradiction
      · rename_i l
        have eq : fillNum k n q = n := by have := bd q; omega
        rw [eq]; rfl
      · exact go
      contradiction
    · simp [fillCell,seqBlock,cellBlock,singleBlock,fillNum]; rfl

def fillLabels (k : ℕ) : BlockLabels (fun n => fillCell (k := k) 2 n) ℕ := by
  let b := fun n => (⟨fillNum k n,(fill_info k n).1,List.range (n+1),List.nodup_range,
    fun u => List.mem_range.trans ((fill_info k n).2.1 u)⟩ :
    Book (fillCell (k := k) 2 n).Ctrl ℕ)
  refine ⟨b,Primrec.list_range.comp .succ,
    (Primrec.const 0).of_eq fun n => (fill_info k n).2.2.1.symm,?_⟩
  intro I C _ c n hn q z h
  exact (((h.rel hn Primrec.nat_lt).branch (h.map Primrec.succ).someKey (.fix none)).both
    ((h.rel (.fix 0) Primrec.eq).branch (.fix (0 : OpRow k))
      (.fix (fun i : Fin k => if i.val = 2 then (1 : Fin 3) else 0)))).eqv
        fun i => ((fill_info k (n i)).2.2.2 (q i) z).symm

def chainLabels {G H : ℕ → RegBlock k} [Nonempty B] [Nonempty D]
    (a : BlockLabels G B) (b : BlockLabels H D) :
    BlockLabels (fun i => seqBlock (G i) (H i)) (B ⊕ D) := by
  let t := fun i => (a.chart i).sum (b.chart i)
  refine ⟨t,prim_sum.comp a.keys b.keys,Primrec.sumInl.comp a.init,?_⟩
  intro I C _ c n hn x z h
  let out := fun i (q : (G (n i)).Ctrl ⊕ (H (n i)).Ctrl) =>
    let s := (seqBlock (G (n i)) (H (n i))).run q z
    ((t (n i)).opt.key s.1,s.2)
  apply Via.sumCases (fun i => a.chart (n i)) (fun i => b.chart (n i)) x h out
  · intro J r y hy
    have e := a.run _ (hn.sub r) y z hy
    refine Via.both ?_ e.right
    have w := ((hn.sub r).map b.init).inrKey B
    have v := (e.left.both w).map (Primrec.option_casesOn (σ := Option (B ⊕ D))
      (α := Option B × (B ⊕ D)) (β := B) (g := fun _ u => some (.inl u)) .fst (Primrec.option_some.comp .snd)
      (Primrec.option_some.comp (Primrec.sumInl.comp .snd)))
    apply v.eqv
    intro j
    dsimp only [out,seqBlock]
    cases ((G (n (r j))).run (y j) z).1 <;> rfl
  intro J r y hy
  have e := b.run _ (hn.sub r) y z hy
  refine Via.both ?_ e.right
  apply (e.left.map (Primrec.option_map₁ (Primrec.sumInr (α := B)))).eqv
  intro j
  dsimp only [out,seqBlock]
  cases ((H (n (r j))).run (y j) z).1 <;> rfl

end
end Parity
