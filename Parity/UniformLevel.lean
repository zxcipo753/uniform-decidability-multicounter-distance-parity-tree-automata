module
public import Parity.UniformGraph
public import Parity.TableSyntax
public import Parity.CompleteIndices

@[expose] public section
namespace Parity
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 65536

def readVector {k : ℕ} (l : List (Fin k × ℕ)) : Values k :=
  fun i => lookupCode 0 l i

theorem vector_prim (k : ℕ) : Primrec (readVector (k := k)) :=
  Primrec.fin_curry.mpr (lookup_prim 0)

def vectorBook (k n : ℕ) : Book (BVec k n) (Values k) := by
  let w := (Book.const (Fin k)).arr (Book.fin (n+1))
  have read (v : BVec k n) : readVector (w.key v) = unpack v := by
    funext i
    unfold readVector lookupCode
    have e : (w.key v).lookup i = some (v i).val :=
      tab_read (Book.const (Fin k)) (Book.fin (n+1)) v _ (book_mem _ i)
    rw [e]
    rfl
  have inj : Function.Injective (unpack (k := k) (b := n)) :=
    fun _ _ e => funext fun i => Fin.ext (congrFun e i)
  refine ⟨unpack,inj,w.keys.map readVector,?_,?_⟩
  · rw [← book_keys,List.map_map]
    have e : readVector ∘ w.key = unpack := funext read
    rw [e]
    exact (List.Nodup.of_map w.key (by rw [book_keys]; exact w.unique)).map inj
  intro b
  rw [List.mem_map]
  constructor
  · rintro ⟨l,h,rfl⟩
    obtain ⟨v,rfl⟩ := (w.valid l).mp h
    exact ⟨v,(read v).symm⟩
  rintro ⟨v,rfl⟩
  exact ⟨_,(w.valid _).mpr ⟨v,rfl⟩,read v⟩

theorem vector_keys (k : ℕ) : Primrec (fun n => (vectorBook k n).keys) :=
  Primrec.list_map (prim_grid.comp (.const (Book.const (Fin k)).keys)
    (Primrec.list_range.comp Primrec.succ)) ((vector_prim k).comp .snd)

variable {I C : Type} [Primcodable C] {c : I → C} {k : ℕ}
    {a : I → RawTable k} {n : I → ℕ}

def capBook (a : RawTable k) (n : ℕ) :=
  (Book.fin (a.1.2.1+1)).prod (vectorBook k (n+1)).opt

theorem effective_cap (ha : Via c a) (hn : Via c n) :
    Effective c (fun i => capBook (a i) (n i)) (fun i => saturate (interpretTable (a i)) (n i)) := by
  have q := ha.left.right.left
  have d := ha.right.left
  refine ⟨ha.left.left,ha.left.right.right.left,ha.left.right.right.right,d.map Primrec.succ,
    ?_,?_,?_,?_⟩
  · simp only [BVec,Fintype.card_prod,Fintype.card_option,Fintype.card_fun,Fintype.card_fin]
    exact (q.map Primrec.succ).op ((((hn.map Primrec.succ).map Primrec.succ).op
      (.fix k) pow_prim).map Primrec.succ) Primrec.nat_mul
  · exact ((q.map Primrec.succ).map Primrec.list_range).op
      (((hn.map Primrec.succ).map (vector_keys k)).map prim_opt) prim_cart
  · refine (q.op ha.right.right.left Primrec.nat_min).both ?_
    exact (Via.fix (some (0 : Values k))).eqv fun i => congrArg some
      (funext fun j => (Nat.min_zero _).symm)
  intro J D inst z u hu l x o r hl hx ho hr
  have tab := ha.pull u hu
  have row := tab.op (hl.both (hx.left.both (ho.both hr))) (fetch_prim k)
  refine row.left.both ((((q.pull u hu).op row.right.left Primrec.nat_min).both ?_).both ?_)
  · exact (((tab.right.right.right.left.both (hn.pull u hu)).both
      (hx.right.both row.right.right.right)).map (fold_prim k)).eqv fun _ => fold_exact ..
  · exact ((hx.right.map Primrec.option_isSome).test.branch
      ((d.pull u hu).op row.right.right.left Primrec.nat_min) (.fix 1)).eqv fun j => by
        change (if ((x j).2.map unpack).isSome = true then _ else _) = _
        simp only [saturate,interpretTable,Option.isSome_map,confine]
        split <;> rfl

def everywhere (s : ℕ) : Plain s (Fin 1) 1 0 0 :=
  ⟨0,fun _ _ _ _ => (false,0,0,Fin.elim0)⟩

theorem everywhere_effective {s : I → ℕ} (h : Via c s) :
    Effective c (fun _ => Book.fin 1) (fun i => everywhere (s i)) :=
  ⟨h,.fix _,.fix _,.fix _,.fix _,.fix _,.fix _,fun _ _ _ _ _ _ _ _ _ _ => .fix (false,0,0)⟩

theorem everywhere_accept {s : ℕ} (t : Tree (Fin s)) : D (everywhere s) t 0 :=
  ⟨fun _ => 0,fun _ => ⟨0,rfl,⟨0,fun _ _ => le_rfl⟩,fun i => ⟨i,le_rfl,rfl⟩⟩,
    fun _ j => Fin.elim0 j⟩

theorem table_inclusion {m : I → ℕ} (ha : Via c a) (hn : Via c n) (hm : Via c m) :
    Testable c (fun i => ∀ t, mixedLevel (interpretTable (a i)) t (n i) →
      mixedLevel (interpretTable (a i)) t (m i)) :=
  (effective_inclusion (effective_cap ha hm) (effective_cap ha hn)).eqv
    fun _ => by simp only [saturation_exact]

theorem table_universal (ha : Via c a) (hn : Via c n) :
    Testable c (fun i => ∀ t, mixedLevel (interpretTable (a i)) t (n i)) :=
  (effective_inclusion (effective_cap ha hn) (everywhere_effective ha.left.left)).eqv
    fun _ => by simp only [saturation_exact,everywhere_accept,true_implies]

def machineAt (k n : ℕ) := interpretTable (readTable k n)

theorem included_prim (k : ℕ) (w : ℕ → RawTable k) (hw : Primrec w) :
    PrimrecPred (fun x : ℕ × ℕ × ℕ => ∀ t, mixedLevel (interpretTable (w x.1)) t x.2.1 →
      mixedLevel (interpretTable (w x.1)) t x.2.2) := by
  have p := Via.base (id : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ)
  exact test_id (table_inclusion (p.left.map hw) p.right.left p.right.right)

theorem equal_prim (k : ℕ) (w : ℕ → RawTable k) (hw : Primrec w) :
    PrimrecPred (fun x : ℕ × ℕ × ℕ => ∀ t, mixedLevel (interpretTable (w x.1)) t x.2.1 ↔
      mixedLevel (interpretTable (w x.1)) t x.2.2) := by
  have sw : Primrec (fun x : ℕ × ℕ × ℕ => (x.1,x.2.2,x.2.1)) :=
    Primrec.fst.pair ((Primrec.snd.comp .snd).pair (Primrec.fst.comp .snd))
  exact ((included_prim k w hw).and ((included_prim k w hw).comp sw)).of_eq fun _ =>
    ⟨fun h t => ⟨h.1 t,h.2 t⟩,fun h => ⟨fun t => (h t).mp,fun t => (h t).mpr⟩⟩

theorem universal_prim (k : ℕ) (w : ℕ → RawTable k) (hw : Primrec w) :
    PrimrecPred (fun x : ℕ × ℕ => ∀ t, mixedLevel (interpretTable (w x.1)) t x.2) := by
  have p := Via.base (id : ℕ × ℕ → ℕ × ℕ)
  exact test_id (table_universal (p.left.map hw) p.right)

end
end Parity
