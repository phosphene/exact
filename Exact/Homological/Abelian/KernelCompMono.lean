import Exact.Category.Core
import Exact.Category.Morphism
import Exact.Homological.Zero
import Exact.Homological.Kernel

universe v u

/-!
# Exact.Homological.Abelian.KernelCompMono (Kernel Equivalence via Monic)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter VIII.3 ("Abelian Categories", p. 199, Proposition 1 Proof).

## Content
`kernelOfCompMono`: If `m` is monic and `f = e ≫ m`, any kernel of `e ≫ m` is a kernel of `e`.
-/

namespace Exact

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

namespace Abelian

/-- **Kernel Equivalence via Monic (Mac Lane VIII.3 Prop 1 Proof):**
    If `m` is monic and `f = e ≫ m`, any kernel of `e ≫ m` is a kernel of `e`. -/
def kernelOfCompMono {X Y I : C} (e : X ⟶ I) (m : I ⟶ Y) (hm : IsMono m)
    {K : C} (k : K ⟶ X) (hk : IsKernel k (e ≫ m)) : IsKernel k e where
  comp_zero := by
    apply hm.cancel_left
    calc
      (k ≫ e) ≫ m = k ≫ (e ≫ m) := by rw [IsAssociative.assoc]
      _ = HasZeroMorphisms.zeroMap K Y := hk.comp_zero
      _ = HasZeroMorphisms.zeroMap K I ≫ m := (HasZeroMorphisms.zero_comp m).symm
  lift := fun {Q} w hw =>
    have hwf : w ≫ (e ≫ m) = HasZeroMorphisms.zeroMap Q Y := by
      calc
        w ≫ (e ≫ m) = (w ≫ e) ≫ m := by rw [← IsAssociative.assoc]
        _ = HasZeroMorphisms.zeroMap Q I ≫ m := by rw [hw]
        _ = HasZeroMorphisms.zeroMap Q Y := HasZeroMorphisms.zero_comp m
    hk.lift w hwf
  lift_comm := fun {Q} w hw =>
    have hwf : w ≫ (e ≫ m) = HasZeroMorphisms.zeroMap Q Y := by
      calc
        w ≫ (e ≫ m) = (w ≫ e) ≫ m := by rw [← IsAssociative.assoc]
        _ = HasZeroMorphisms.zeroMap Q I ≫ m := by rw [hw]
        _ = HasZeroMorphisms.zeroMap Q Y := HasZeroMorphisms.zero_comp m
    hk.lift_comm w hwf
  uniq := fun {Q} w hw l hl =>
    have hwf : w ≫ (e ≫ m) = HasZeroMorphisms.zeroMap Q Y := by
      calc
        w ≫ (e ≫ m) = (w ≫ e) ≫ m := by rw [← IsAssociative.assoc]
        _ = HasZeroMorphisms.zeroMap Q I ≫ m := by rw [hw]
        _ = HasZeroMorphisms.zeroMap Q Y := HasZeroMorphisms.zero_comp m
    hk.uniq w hwf l hl

end Abelian

end Exact
