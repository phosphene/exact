import Exact.Category.Core
import Exact.Category.Morphism
import Exact.Homological.Zero
import Exact.Homological.Kernel

universe v u

/-!
# Exact.Homological.Abelian.CokernelOfKernelComp (Normal Epimorphism Cokernel Extension)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter VIII.3 ("Abelian Categories", p. 199, Proposition 1).

## Content
`cokernelOfKernelComp`: Given `k : K ⟶ X` with `IsKernel k e`, and `e` normal epic
(`IsCokernel u e` for some `u : W ⟶ X`), constructs `IsCokernel k e`.
-/

namespace Exact

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

namespace Abelian

/-- Helper for vanishing of `u ≫ w` via factor `u'` through `k`. -/
theorem cokernel_comp_factor_zero {W X K W' : C} (k : K ⟶ X) (u : W ⟶ X) (u' : W ⟶ K)
    (hu'Comm : u' ≫ k = u) (w : X ⟶ W') (hw : k ≫ w = HasZeroMorphisms.zeroMap K W') :
    u ≫ w = HasZeroMorphisms.zeroMap W W' := by
  have h1 : u ≫ w = (u' ≫ k) ≫ w := by rw [← hu'Comm]
  have h2 : (u' ≫ k) ≫ w = u' ≫ (k ≫ w) := by rw [IsAssociative.assoc]
  have h3 : u' ≫ (k ≫ w) = u' ≫ HasZeroMorphisms.zeroMap K W' := by rw [hw]
  have h4 : u' ≫ HasZeroMorphisms.zeroMap K W' = HasZeroMorphisms.zeroMap W W' :=
    HasZeroMorphisms.comp_zero u'
  exact h1.trans (h2.trans (h3.trans h4))

/-- In a category where epimorphisms are normal, if `k` is a kernel of `e` and `e` is epic
    and a cokernel of some `u`, then `e` is the cokernel of `k`. -/
def cokernelOfKernelComp {X I : C} (e : X ⟶ I) [heEpi : IsEpi e]
    {K : C} (k : K ⟶ X) (hke : IsKernel k e)
    {W : C} (u : W ⟶ X) (huCoker : IsCokernel u e) : IsCokernel k e where
  zero_comp := hke.comp_zero
  desc := fun {W'} w hw =>
    have hu_comp_e : u ≫ e = HasZeroMorphisms.zeroMap W I := huCoker.zero_comp
    let u' := hke.lift u hu_comp_e
    have hu'Comm : u' ≫ k = u := hke.lift_comm u hu_comp_e
    have huw := cokernel_comp_factor_zero k u u' hu'Comm w hw
    huCoker.desc w huw
  desc_comm := fun {W'} w hw => by
    have hu_comp_e : u ≫ e = HasZeroMorphisms.zeroMap W I := huCoker.zero_comp
    let u' := hke.lift u hu_comp_e
    have hu'Comm : u' ≫ k = u := hke.lift_comm u hu_comp_e
    have huw := cokernel_comp_factor_zero k u u' hu'Comm w hw
    exact huCoker.desc_comm w huw
  uniq := fun {W'} w hw l hl => by
    have hu_comp_e : u ≫ e = HasZeroMorphisms.zeroMap W I := huCoker.zero_comp
    let u' := hke.lift u hu_comp_e
    have hu'Comm : u' ≫ k = u := hke.lift_comm u hu_comp_e
    have huw := cokernel_comp_factor_zero k u u' hu'Comm w hw
    have hDescComm := huCoker.desc_comm w huw
    apply heEpi.cancel_right
    rw [hl, hDescComm]

end Abelian

end Exact
