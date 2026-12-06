import Exact.Category.Core
import Exact.Homological.Zero
import Exact.Homological.Kernel

universe v u

/-!
# Exact.Sequence (Short and Long Exact Sequences)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter VIII.3 ("Abelian Categories") and Chapter VIII.4 ("Diagram Lemmas").

Alexander Grothendieck (1957), *Tôhoku*.

## Mathematical Structure
In a category with zero morphisms, kernels, and cokernels:
A pair of composable morphisms:
`A ──f──> B ──g──> C`
is **exact at `B`** if `f ≫ g = 0` and the canonical comparison from the image of `f`
to the kernel of `g` is an isomorphism.

A sequence:
`0 ───> A ──f──> B ──g──> C ───> 0`
is a **short exact sequence** if:
1. `f` is monic (kernel of `g`),
2. `g` is epi (cokernel of `f`),
3. The sequence is exact at `B`.
-/

namespace Exact

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- A pair of arrows `f : A ⟶ B` and `g : B ⟶ C` is a complex if `f ≫ g = 0`. -/
class IsComplex {A B C : C} (f : A ⟶ B) (g : B ⟶ C) : Prop where
  comp_zero : f ≫ g = HasZeroMorphisms.zeroMap A C

/-- A short exact sequence `0 ⟶ A ──f──> B ──g──> C ⟶ 0`. -/
structure ShortExactSequence (A B C : C) where
  f : A ⟶ B
  g : B ⟶ C
  is_mono_f : IsMono f
  is_epi_g : IsEpi g
  comp_zero : f ≫ g = HasZeroMorphisms.zeroMap A C
  is_kernel_f : IsKernel f g
  is_coker_g : IsCokernel f g

end Exact
