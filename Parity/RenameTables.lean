module
public import Parity.WriteTable
@[expose] public section
namespace Parity
noncomputable section
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 65536
variable {S Q O R S' Q' O' R' : Type} {k d e : ℕ}
    {A : Mixed S Q O R k d} {N : Mixed S' Q' O' R' k e}

def TableIso.back (f : TableIso A N) : TableIso N A := by
  refine ⟨f.letter.symm,f.state.symm,f.offer.symm,f.reply.symm,by rw [f.init]; simp,
    f.signs.symm,?_⟩
  intro a q o r
  have h := f.step (f.letter.symm a) (f.state.symm q) (f.offer.symm o) (f.reply.symm r)
  simp only [Equiv.apply_symm_apply] at h
  exact ⟨h.1.symm,(f.state.eq_symm_apply.mpr h.2.1.symm),h.2.2.1.symm,h.2.2.2.symm⟩

theorem iso_accept (f : TableIso A N) (t : Tree S) (t' : Tree S')
    (l : ∀ h, t' h = f.letter (t h)) (n : ℕ) :
    mixedLevel A t n → mixedLevel N t' n := by
  rintro ⟨s,win,ok⟩
  let u : Runner O' R' := fun h => f.offer (s (h.map f.reply.symm))
  let x := location (mixedPlain A) t s
  let y := location (mixedPlain N) t' u
  have pos : ∀ h, y h = ((x (h.map f.reply.symm)).1,f.state (x (h.map f.reply.symm)).2) := by
    intro h
    induction h with
    | nil => exact Prod.ext rfl f.init
    | cons b h ih =>
      let z := x (h.map f.reply.symm)
      have g := f.step (t z.1) z.2 (s (h.map f.reply.symm)) (f.reply.symm b)
      simp only [Equiv.apply_symm_apply] at g
      change location _ _ _ _ = _
      rw [location]
      change (let v := y h; let w := (mixedPlain N).next (t' v.1) v.2 (u h) b;
        (w.1 :: v.1,w.2.1)) = _
      simp only [ih,l]
      exact Prod.ext (congrArg (fun j => j :: z.1) g.1) g.2.1
  have data (h : List R') (b : R') :
      (edge (mixedPlain N) t' u h b).2.2.1.val =
        (edge (mixedPlain A) t s (h.map f.reply.symm) (f.reply.symm b)).2.2.1.val ∧
      instructions N t' u h b = instructions A t s (h.map f.reply.symm) (f.reply.symm b) := by
    let z := x (h.map f.reply.symm)
    have g := f.step (t z.1) z.2 (s (h.map f.reply.symm)) (f.reply.symm b)
    simp only [Equiv.apply_symm_apply] at g
    unfold edge instructions
    unfold y at pos
    simp only [pos,l]
    exact g.2.2
  refine ⟨u,fun r => ?_,fun h => ?_⟩
  · have path : ∀ i, (past r i).map f.reply.symm = past (f.reply.symm ∘ r) i := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih => rw [past,List.map_cons,ih]; rfl
    simp only [fun h b => (data h b).1,path]
    exact win (f.reply.symm ∘ r)
  · have eq : amounts N t' u n h = amounts A t s n (h.map f.reply.symm) := by
      induction h with
      | nil => rfl
      | cons b h ih => rw [amounts_cons,List.map_cons,amounts_cons,ih,f.signs,(data h b).2]
    rw [eq]
    exact ok _

theorem iso_level (f : TableIso A N) (t : Tree S) (n : ℕ) :
    mixedLevel N (f.letter ∘ t) n ↔ mixedLevel A t n :=
  ⟨iso_accept f.back _ _ (fun _ => (f.letter.symm_apply_apply _).symm) n,
    iso_accept f _ _ (fun _ => rfl) n⟩

theorem iso_all (f : TableIso A N) (p : (ℕ → Prop) → Prop) :
    (∀ t, p (mixedLevel N t)) ↔ ∀ t, p (mixedLevel A t) := by
  have eq (t) : mixedLevel N (f.letter ∘ t) = mixedLevel A t :=
    funext fun n => propext (iso_level f t n)
  refine ⟨fun h t => eq t ▸ h _,fun h t => ?_⟩
  have u := h (f.letter.symm ∘ t)
  rw [← eq,show f.letter ∘ (f.letter.symm ∘ t) = t by funext; simp] at u
  exact u

def increasingLevels (A : Mixed S Q O R k d) :=
  ∀ n t, mixedLevel A t n → mixedLevel A t (n+1)
def properLevels (A : Mixed S Q O R k d) :=
  ∃ t, ∀ n, ¬ mixedLevel A t n
def fullLevels (A : Mixed S Q O R k d) :=
  ∀ t, ∃ n, mixedLevel A t n

theorem iso_properties (f : TableIso A N) :
    (eventuallyFixed N ↔ eventuallyFixed A) ∧ (uniformMixed N ↔ uniformMixed A) ∧
    (increasingLevels N ↔ increasingLevels A) ∧ (properLevels N ↔ properLevels A) ∧
    (fullLevels N ↔ fullLevels A) := by
  refine ⟨exists_congr fun b => forall_congr' fun m => forall_congr' fun _ =>
    iso_all f (fun g => g m ↔ g b),exists_congr fun n => iso_all f (fun g => g n),
    forall_congr' fun n => iso_all f (fun g => g n → g (n+1)),?_,
    iso_all f (fun g => ∃ i, g i)⟩
  simpa [properLevels] using not_congr (iso_all f (fun g => ¬∀ n, ¬g n))

def encodeData {T : Type} [Primcodable T] (x : T) := Encodable.encode x

def StandardDecoder (k : ℕ) (w : ℕ → RawTable k) :=
  Primrec w ∧ ∀ t, w (encodeData t) = t

theorem parse_all {T : Type} [Primcodable T] (d : T) : ∀ x, parseCode d (encodeData x) = x :=
  fun x => by simp [parseCode,encodeData]

theorem standard_decoder (k : ℕ) : StandardDecoder k (readTable k) := by
  refine ⟨read_prim _,?_⟩
  unfold readTable
  exact parse_all _

theorem compiled_family {B D : Type} {X Y : ℕ → Type} [Fintype S] [Fintype R] [Nonempty R] [DecidableEq S]
    [Primcodable S] [Primcodable R] [Primcodable B] [Primcodable D]
    {F : ∀ i, Mixed S (X i) (Y i) R k d} (h : MixedLabels F B D)
    {w : ℕ → RawTable k} (hw : StandardDecoder k w) :
    ∃ g : ℕ → ℕ, Primrec g ∧ ∀ i, ∃ f : TableIso (F i) (interpretTable (w (g i))),
      (w (g i)).1.1 = (Book.const S).keys.length ∧
      ∀ x, (f.letter x).val = (Book.const S).rank x := by
  let t := fun i => writeTable (Book.const S) (h.states i) (h.offers i) (Book.const R) (F i)
  refine ⟨fun i => encodeData (t i),Primrec.encode.comp (write_prim h),fun i => ?_⟩
  rw [hw.2]
  exact ⟨tableIso _ _ _ _ _,rfl,fun _ => rfl⟩

end
end Parity
