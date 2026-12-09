import Exact.Category.Core
import Exact.Homological.Zero
import Exact.Homological.Kernel
import Exact.Functor.Core.Prefunctor
import Exact.Functor.Core.Functor

universe v1 v2 u1 u2

/-!
# Exact.Functor.Exact.LeftExact (Kernel Preservation / Left Exactness)

## Conceptual Genealogy
- Saunders Mac Lane (1963), *Homology*, Chapter XII ("Abelian Categories").
- Saunders Mac Lane (1971), *Categories for the Working Mathematician*, Chapter VIII.3.

## Content
A functor is **left exact** (kernel-preserving) if whenever $k : K \to X$ is a kernel of $f : X \to Y$,
$F(k)$ is a kernel of $F(f)$.
-/

namespace Exact.Functor.Exact

open Exact

/-- A functor preserves kernels (is left exact) if it maps kernel diagrams to kernel diagrams. -/
class PreservesKernels {C : Type u1} [Category.{v1} C] [HasZeroMorphisms C]
    {D : Type u2} [Category.{v2} D] [HasZeroMorphisms D]
    (F : Functor C D) : Type (max u1 v1 u2 v2) where
  preserves_kernel : {X Y K : C} → (k : K ⟶ X) → (f : X ⟶ Y) →
    IsKernel k f → IsKernel (F.map k) (F.map f)

/-- A functor preserves cokernels (is right exact) if it maps cokernel diagrams to cokernel diagrams. -/
class PreservesCokernels {C : Type u1} [Category.{v1} C] [HasZeroMorphisms C]
    {D : Type u2} [Category.{v2} D] [HasZeroMorphisms D]
    (F : Functor C D) : Type (max u1 v1 u2 v2) where
  preserves_cokernel : {X Y Q : C} → (f : X ⟶ Y) → (c : Y ⟶ Q) →
    IsCokernel f c → IsCokernel (F.map f) (F.map c)

/-- A functor is exact if it preserves both kernels and cokernels. -/
class IsExactFunctor {C : Type u1} [Category.{v1} C] [HasZeroMorphisms C]
    {D : Type u2} [Category.{v2} D] [HasZeroMorphisms D]
    (F : Functor C D) : Type (max u1 v1 u2 v2) where
  preserves_kern : PreservesKernels F
  preserves_coker : PreservesCokernels F

end Exact.Functor.Exact
