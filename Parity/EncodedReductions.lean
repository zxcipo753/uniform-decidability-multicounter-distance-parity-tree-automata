module
public import Parity.CodeHierarchy
@[expose] public section
namespace Parity
open scoped Classical
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 65536

variable {w : ℕ → RawTable 2} {v : ℕ → RawTable 4} {L : ℕ → Prop}

theorem alt_hard (hw : StandardDecoder 2 w) (p : SigmaTwoSet L) :
    ∃ g : ℕ → ℕ, Primrec g ∧ ∀ n,
      (L n ↔ altProblem w (g n)) ∧ singlePair (w (g n)) ∧
      increasingLevels (interpretTable (w (g n))) ∧ properLevels (interpretTable (w (g n))) := by
  obtain ⟨f,c,eq⟩ := p
  obtain ⟨T,h⟩ := event_tester c
  obtain ⟨g,b,run⟩ := write_one hw T true false
  refine ⟨g,b,fun n => ?_⟩
  obtain ⟨iso,_⟩ := run n
  have ok := single_iso _ _ _ iso
  have r := alternating_reduction (indexedProgram T n true)
  have e := iso_properties iso
  exact ⟨(eq n).trans ((h n).symm.trans (r.2.2.symm.trans
    (e.1.symm.trans (and_iff_right ok).symm))),ok,e.2.2.1.mpr r.1,e.2.2.2.1.mpr r.2.1⟩

theorem pair_hard (hw : StandardDecoder 4 v) (p : SigmaTwoSet L) :
    ∃ g : ℕ → ℕ, Primrec g ∧ ∀ n,
      (L n ↔ pairProblem v (g n)) ∧ twoPair (v (g n)) ∧
      increasingLevels (interpretTable (v (g n))) ∧ properLevels (interpretTable (v (g n))) := by
  obtain ⟨f,c,eq⟩ := p
  obtain ⟨T,h⟩ := event_tester c
  obtain ⟨g,b,run⟩ := write_two hw T
  refine ⟨g,b,fun n => ?_⟩
  obtain ⟨iso⟩ := run n
  let := programEquality T n
  have ok := two_iso (indexedProgram T n true) iso
  have r := two_pair_reduction (indexedProgram T n true)
  have e := iso_properties iso
  have inc := e.2.2.1.mpr r.1
  exact ⟨(eq n).trans ((h n).symm.trans (r.2.2.symm.trans
    (e.1.symm.trans ((and_iff_right inc).symm.trans (and_iff_right ok).symm)))),
    ok,inc,e.2.2.2.1.mpr r.2.1⟩

theorem nd_hard (hw : StandardDecoder 2 w) (p : SigmaOneSet L) :
    ∃ g : ℕ → ℕ, Primrec g ∧ ∀ n,
      (L n ↔ ndProblem w (g n)) ∧ singlePair (w (g n)) ∧ byDirection (w (g n)) ∧
      increasingLevels (interpretTable (w (g n))) ∧ fullLevels (interpretTable (w (g n))) := by
  obtain ⟨f,c,eq⟩ := p
  obtain ⟨T,h⟩ := halt_families c
  obtain ⟨g,b,run⟩ := write_one hw T false false
  refine ⟨g,b,fun n => ?_⟩
  obtain ⟨iso,_⟩ := run n
  have ok := single_iso _ _ _ iso
  have dir := direction_iso iso (fun s q o r => (one_direction _ _ s q o r).1)
  have e := iso_properties iso
  have r := uniform_reduction (indexedProgram T n false)
  exact ⟨(eq n).trans ((h n).1.symm.trans (e.2.1.symm.trans
    ((and_iff_right dir).symm.trans (and_iff_right ok).symm))),
    ok,dir,e.2.2.1.mpr r.1,e.2.2.2.2.mpr r.2.1⟩

def cylinder (m j : ℕ) : Set (Tree (Fin m)) := {t | (t []).val = j}

def taggedInputs (m j : ℕ) (a : RawTable 2) :=
  a.1.1 = m ∧ singlePair a ∧ byDirection a ∧ increasingLevels (interpretTable a) ∧
    ∀ t, (∃ n, mixedLevel (interpretTable a) t n) ↔ (t []).val = j

theorem cylinder_regular (k : ℕ) :
    let b := Book.const (Option (Flags k))
    let C := cylinder b.keys.length (b.rank none)
    RegularLanguage C ∧ (∃ t, t ∈ C) ∧ (∃ t, t ∉ C) := by
  let b := Book.const (Option (Flags k))
  let f := b.number rfl
  let C := cylinder b.keys.length (b.rank none)
  have eq (t : Tree (Fin b.keys.length)) : t ∈ C ↔ (f.symm ∘ t) ∈ tagSet k := by
    change (t []).val = (f none).val ↔ f.symm (t []) = none
    rw [← Fin.ext_iff,Equiv.symm_apply_eq]
  refine ⟨?_,⟨fun _ => f none,rfl⟩,fun _ => f (some (fun _ => true)),?_⟩
  · obtain ⟨Z,U,V,d,z,u,v,o,r,A,hA⟩ := tag_regular k
    let N : TreeAut (Fin b.keys.length) Z U V 0 d :=
      ⟨A.start,fun s => A.next (f.symm s)⟩
    refine ⟨Z,U,V,d,z,u,v,o,r,N,fun t => ?_⟩
    rw [eq,hA]
    have acc (s : Runner U V) : Accept A (f.symm ∘ t) s ↔ Accept N t s := by
      have loc (l) : location A (f.symm ∘ t) s l = location N t s l := by
        induction l with
        | nil => rfl
        | cons x l ih => rw [location,ih]; rfl
      unfold Accept edge
      simp only [loc]
      rfl
    exact exists_congr fun s => and_congr (acc s) (iff_of_true
      (fun _ i => Fin.elim0 i) (fun _ i => Fin.elim0 i))
  intro h
  exact Option.some_ne_none _ (rank_inj b h)

theorem tagged_hard (hw : StandardDecoder 2 w) (p : SigmaOneSet L) :
    ∃ m j, RegularLanguage (cylinder m j) ∧ (∃ t, t ∈ cylinder m j) ∧
      (∃ t, t ∉ cylinder m j) ∧ ∃ g : ℕ → ℕ, Primrec g ∧ ∀ n,
        taggedInputs m j (w (g n)) ∧ (L n ↔ eventuallyFixed (interpretTable (w (g n)))) := by
  obtain ⟨f,c,eq⟩ := p
  obtain ⟨T,h⟩ := halt_families c
  obtain ⟨g,b,run⟩ := write_one hw T false true
  obtain ⟨reg,inside,outside⟩ := cylinder_regular T.k
  refine ⟨_,_,reg,inside,outside,g,b,fun n => ?_⟩
  obtain ⟨iso,size,key⟩ := run n
  have ok := single_iso _ _ _ iso
  have dir := direction_iso iso (fun s q o r => (one_direction _ _ s q o r).1)
  have e := iso_properties iso
  have r := tag_reduction (indexedProgram T n false)
  refine ⟨⟨size,ok,dir,e.2.2.1.mpr r.1,fun t => ?_⟩,(eq n).trans ((h n).2.symm.trans e.1.symm)⟩
  let s := iso.letter.symm ∘ t
  have same : iso.letter ∘ s = t := by funext; simp [s]
  have lang := (exists_congr (iso_level iso s)).trans (r.2.2.2.2.1 s)
  rw [same] at lang
  refine lang.trans ?_
  change iso.letter.symm (t []) = none ↔ _
  rw [Equiv.symm_apply_eq,← key none,Fin.ext_iff]

theorem tagged_undecidable (hw : StandardDecoder 2 w) :
    ∃ m j, RegularLanguage (cylinder m j) ∧ (∃ t, t ∈ cylinder m j) ∧
      (∃ t, t ∉ cylinder m j) ∧ ¬ ∃ D : ℕ → Prop, ComputablePred D ∧
        ∀ n, taggedInputs m j (w n) → (D n ↔ eventuallyFixed (interpretTable (w n))) := by
  obtain ⟨f,hf,bad⟩ := hard_relation
  obtain ⟨m,j,r,a,b,g,p,h⟩ := tagged_hard hw
    (L := fun n => ∃ v, f (n,v) = true) ⟨f,hf.to_comp,fun _ => Iff.rfl⟩
  refine ⟨m,j,r,a,b,?_⟩
  rintro ⟨D,⟨d,c⟩,ans⟩
  have test : ComputablePred (fun n => D (g n)) := ⟨fun i => d (g i),c.comp p.to_comp⟩
  exact bad (test.of_eq fun i => (ans _ (h i).1).trans (h i).2.symm)

end
end Parity
