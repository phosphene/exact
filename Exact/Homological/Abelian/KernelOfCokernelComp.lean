import Exact.Category.Core
import Exact.Category.Morphism
import Exact.Homological.Zero
import Exact.Homological.Kernel

universe v u

/-!
# Exact.Homological.Abelian.KernelOfCokernelComp (Normal Monomorphism Kernel Extension)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter VIII.3 ("Abelian Categories", p. 199, Proposition 1 Dual).

## Content
`kernelOfCokernelComp`: Dual of `cokernelOfKernelComp`. Given `p : X ⟶ Q` with `IsCokernel m p`,
and `m` normal monic (`IsKernel m u` for some `u : X ⟶ W`), constructs `IsKernel m p`.
-/

namespace Exact

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

namespace Abelian

/-- Helper for vanishing of `w ≫ u` via factoring `u` through `p`. -/
theorem kernel_comp_factor_zero {X Q W W' : C} (p : X ⟶ Q) (u : X ⟶ W) (u' : Q ⟶ W)
    (hu'Comm : p ≫ u' = u) (w : W' ⟶ X) (hw : w ≫ p = HasZeroMorphisms.zeroMap W' Q) :
    w ≫ u = HasZeroMorphisms.zeroMap W' W := by
  calc
    w ≫ u = w ≫ (p ≫ u') := by rw [← hu'Comm]
    _ = (w ≫ p) ≫ u' := by rw [← IsAssociative.assoc]
    _ = HasZeroMorphisms.zeroMap W' Q ≫ u' := by rw [hw]
    _ = HasZeroMorphisms.zeroMap W' W := HasZeroMorphisms.zero_comp u'

/-- Dual of `cokernelOfKernelComp`: if `p` is a cokernel of `m` and `m` is monic
    and a kernel of some `u`, then `m` is the kernel of `p`. -/
def kernelOfCokernelComp {K X : C} (m : K ⟶ X) [hmMono : IsMono m]
    {Q : C} (p : X ⟶ Q) (hmp : IsCokernel m p)
    {W : C} (u : X ⟶ W) (huKer : IsKernel m u) : IsKernel m p where
  comp_zero := hmp.zero_comp
  lift := fun {W'} w hw =>
    let u' := hmp.desc u huKer.comp_zero
    let hu'Comm : p ≫ u' = u := hmp.desc_comm u huKer.comp_zero
    let hwu := kernel_comp_factor_zero p u u' hu'Comm w hw
    huKer.lift w hwu
  lift_comm := fun {W'} w hw => by
    let u' := hmp.desc u huKer.comp_zero
    have hu'Comm : p ≫ u' = u := hmp.desc_comm u huKer.comp_zero
    have hwu := kernel_comp_factor_zero p u u' hu'Comm w hw
    exact huKer.lift_comm w hwu
  uniq := fun {W'} w hw l hl => by
    let u' := hmp.desc u huKer.comp_zero
    have hu'Comm : p ≫ u' = u := hmp.desc_comm u huKer.comp_zero
    have hwu := kernel_comp_factor_zero p u u' hu'Comm w hw
    have hLiftComm := huKer.lift_comm w hwu
    apply hmMono.cancel_left
    rw [hl, hLiftComm]

end Abelian

end Exact
