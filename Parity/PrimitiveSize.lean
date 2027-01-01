module
public import Parity.PrimitiveTables
@[expose] public section
namespace Parity

theorem pow_prim : Primrec₂ (fun x y : ℕ => x^y) := Primrec₂.unpaired'.mp Nat.Primrec.pow
theorem pairedSize_prim : Primrec₂ pairedSize :=
  (Primrec.nat_mul.comp (Primrec.fst.comp .fst) (Primrec.fst.comp .snd)).pair
    (Primrec.nat_mul.comp (Primrec.snd.comp .fst) (Primrec.snd.comp .snd))

theorem before_prim : Primrec₂ beforeSize :=
  (Primrec.nat_mul.comp .fst (Primrec.fst.comp .snd)).pair (Primrec.snd.comp .snd)
theorem parallel_prim : Primrec₂ parallelSize :=
  (pow_prim.comp (Primrec.fst.comp .snd) .fst).pair (pow_prim.comp (Primrec.snd.comp .snd) .fst)
theorem mem_prim : Primrec memSize :=
  Primrec.nat_mul.comp .fst (pow_prim.comp (pow_prim.comp (.const 2) .snd) .snd)
theorem flow_prim : Primrec₂ flowSize := by
  have ag : Primrec ageSize := pow_prim.comp .succ .id
  exact Primrec.nat_rec (g := fun c y => flowStep c y.2) (.const (1,1))
    (pairedSize_prim.comp (.const _) (pairedSize_prim.comp ((ag.comp .fst).pair (.const 2))
      (before_prim.comp (ag.comp .fst) (parallel_prim.comp .fst (Primrec.snd.comp .snd)))))
theorem parity_prim : Primrec₂ paritySize := by
  have w : Primrec (fun x : ℕ × ℕ => x.1*(2*2)) := Primrec.nat_mul.comp .fst (.const _)
  exact parallel_prim.comp (Primrec.succ.comp .snd)
    (before_prim.comp (pow_prim.comp (.const 2) w) (flow_prim.comp w w))

theorem cmp_prim : Primrec (fun x : (ℕ × ℕ × ℕ × ℕ) => cmpSize x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  have t : Primrec (fun x : (ℕ × ℕ × ℕ × ℕ) => checkSize x.2.2.2) :=
    pairedSize_prim.comp ((Primrec.const 1).pair
      (Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp .snd)))) (.const _)
  exact mem_prim.comp (pairedSize_prim.comp
    (parity_prim.comp (Primrec.nat_mul.comp (Primrec.fst.comp .snd) (mem_prim.comp t))
      (Primrec.succ.comp (Primrec.nat_mul.comp (.const 2) (Primrec.snd.comp t))))
    (parity_prim.comp .fst (Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp .snd)))))

end Parity
