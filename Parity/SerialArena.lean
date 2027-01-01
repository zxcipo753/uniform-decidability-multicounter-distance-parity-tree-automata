module
public import Parity.Spelling
public import Parity.Regular

@[expose] public section
namespace Parity

abbrev Addr := List (Option Bool)
def readAddr (v : Addr) : List Bool := v.filterMap id

structure Site (Q : Type) (k : ℕ) where
  node : Addr
  state : Q
  order : OrderMap k
  todo : List (Action k)
  size : todo.length ≤ k

variable {S Q O R : Type} {k d N n K : ℕ}
  {A : TreeAut S Q O R k d} {t : Tree S}

def actions (u : Fin k → Fin 3) := (List.finRange k).map fun i => code i (u i)

theorem actions_length (u : Fin k → Fin 3) : (actions u).length = k := by simp [actions]

def executeAll (v : Values k) : List (Action k) → Values k
  | [] => v
  | a :: L => executeAll (act a v) L

def eachSafe (n : ℕ) (v : Values k) : List (Action k) → Prop
  | [] => ∀ i, v i ≤ n
  | a :: L => (∀ i, v i ≤ n) ∧ eachSafe n (act a v) L

theorem actions_behavior {v : Values k} {u : Fin k → Fin 3} :
    executeAll v (actions u) = vector u v ∧
    ((∀ i, v i ≤ n) → (∀ i, vector u v i ≤ n) → eachSafe n v (actions u)) := by
  let ts := fun _ : Fin k => ([] : List ℕ)
  have eq : ∀ L v, executeAll v (L.map fun i => code i (u i)) = runList v (chain u ts L) ∧
      (eachSafe n v (L.map fun i => code i (u i)) ↔ safe n v (chain u ts L)) := by
    intro L v
    induction L generalizing v with
    | nil => exact ⟨rfl,Iff.rfl⟩
    | cons a L ih => exact ⟨(ih _).1,and_congr Iff.rfl (ih _).2⟩
  unfold actions
  constructor
  · rw [(eq _ _).1]
    funext a
    rw [chain_vector _ _ _ _ (List.nodup_finRange _)]
    simp
  · exact fun s e => (eq _ _).2.mpr (chain_safe _ _ _ _ (List.nodup_finRange _) s (fun i _ => e i))

def idleSite (v : Addr) (q : Q) (o : OrderMap k) : Site Q k := ⟨v,q,o,[],Nat.zero_le _⟩

def prescribe (x : Site Q k) : Action k := x.todo.headD .idle

def dispatch (A : TreeAut S Q O R k d) (t : Tree S) (x : Site Q k) (u : O) (r : R) :
    Site Q k × ℕ :=
  match eq : x.todo with
  | [] =>
    let e := A.next (t (readAddr x.node)) x.state u r
    (⟨some e.1 :: x.node,e.2.1,x.order,actions e.2.2.2,(actions_length _).le⟩,e.2.2.1.val)
  | a :: L => (⟨none :: x.node,x.state,perm x.order a,L,by
      have h := x.size; rw [eq,List.length_cons] at h; omega⟩,0)

def serialArena (A : TreeAut S Q O R k d) (t : Tree S) : Arena (Site Q k) (O × Cmd) R where
  offer x u := spelled x.order (prescribe x) u.2
  cmd := Prod.snd
  ok _ _ _ := True
  dest x u r := some (dispatch A t x u.1 r).1
  priority x u r := (dispatch A t x u.1 r).2
  mark _ _ _ := 0

theorem serial_levels (hk : 0 < k) (A : TreeAut S Q O R k d) (t : Tree S) :
    Levels (serialArena A t) k ∧ BareEnds (serialArena A t) := by
  refine ⟨⟨by omega,?_⟩,?_⟩
  · rintro x ⟨u,c⟩ L o h
    change c = .inner L at h
    subst c
    apply spelling_nested (show spelled x.order (prescribe x) (.inner L) from o)
    exact fun M s => ⟨(u,.inner M),s,rfl,rfl,rfl,rfl⟩
  · rintro x ⟨u,c⟩ r y o _ h
    change c = .bare at h
    subst c
    change Spelling k (idx x.order (prescribe x)) (symbolOf (prescribe x)) .bare at o
    generalize idx x.order (prescribe x) = i at o
    generalize symbolOf (prescribe x) = b at o
    cases o

theorem serial_tree (A : TreeAut S Q O R k d) (t : Tree S) :
    ChildTree (serialArena A t) Site.node ∧ BoundedPriorities (serialArena A t) d := by
  constructor
  · intro x u r y _ dst
    obtain rfl := Option.some.inj dst
    change ∃ a, (dispatch A t x u.1 r).1.node = a :: x.node
    unfold dispatch
    split <;> exact ⟨_,rfl⟩
  · intro x u r _ _ _
    change (dispatch A t x u.1 r).2 ≤ d
    unfold dispatch
    split
    · exact Nat.le_of_lt_succ (Fin.isLt _)
    · exact Nat.zero_le _

def orderIndex (o : OrderMap k) : Fin k → Fin k := fun a => ⟨o.pos a,o.bound a⟩

theorem order_inj : Function.Injective (orderIndex (k := k)) := by
  rintro ⟨p,b,i⟩ ⟨q,c,j⟩ eq
  have : p = q := funext fun a => congrArg Fin.val (congrFun eq a)
  subst q
  rfl

def actionIndex (a : Action k) : Option (Bool × Fin k) :=
  Action.casesOn (motive := fun _ => Option (Bool × Fin k)) a
    none (fun i => some (true,i)) (fun i => some (false,i))

theorem action_inj : Function.Injective (actionIndex (k := k)) := by
  intro a b
  cases a <;> cases b <;> simp [actionIndex]

abbrev SiteIndex (Q : Type) (k : ℕ) :=
  Q × (Fin k → Fin k) × (Fin k → Option (Option (Bool × Fin k)))

def siteIndex (x : Site Q k) : SiteIndex Q k :=
  (x.state,orderIndex x.order,fun i => x.todo[i.val]?.map actionIndex)

theorem site_inj {x y : Site Q k} (loc : x.node = y.node) (eq : siteIndex x = siteIndex y) : x = y := by
  obtain ⟨v,q,o,L,l⟩ := x
  obtain ⟨w,r,p,M,m⟩ := y
  simp only [siteIndex,Prod.mk.injEq] at eq
  obtain ⟨rfl,e,g⟩ := eq
  obtain rfl := order_inj e
  change v = w at loc
  subst w
  have same : L = M := by
    apply List.ext_getElem?
    intro j
    by_cases lt : j < k
    · have a := congrFun g ⟨j,lt⟩
      change L[j]?.map actionIndex = M[j]?.map actionIndex at a
      cases h : L[j]? <;> cases u : M[j]? <;> rw [h,u] at a <;> simp only [Option.map] at a
      · contradiction
      · contradiction
      · exact congrArg some (action_inj (Option.some.inj a))
    · rw [List.getElem?_eq_none (by omega : L.length ≤ j),
        List.getElem?_eq_none (by omega : M.length ≤ j)]
  subst M
  rfl

def serialWidth (Q : Type) [Fintype Q] (k : ℕ) := Fintype.card (SiteIndex Q k)

theorem serial_width [Fintype Q] (k : ℕ) :
    Narrow (Site.node (Q := Q) (k := k)) (fun _ => True) (serialWidth Q k) := by
  intro v
  let U := bundle (Site.node (Q := Q) (k := k)) (fun _ => True) v
  have inj : Set.InjOn siteIndex U := fun _ x _ y => site_inj (x.1.trans y.1.symm)
  have card := Set.ncard_le_ncard_of_injOn siteIndex (fun _ _ => Set.mem_univ _) inj
    (Set.finite_univ)
  rw [Set.ncard_univ,Nat.card_eq_fintype_card] at card
  exact ⟨Set.Finite.of_injOn (fun _ _ => Set.mem_univ _) inj (Set.finite_univ),card⟩

end Parity
