import Exact.Category.Core
import Exact.Category.Morphism
import Exact.Homological.Zero
import Exact.Homological.Kernel

universe v u

/-!
# Exact.Homological.Galois.Factorization (Canonical Factorization Construction)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter VIII.1 ("Kernels and Cokernels", pp. 191–194).

## Content
- `CanonicalFactorization f`: Factorization $f = q ≫ m$ where $m = \ker(\operatorname{coker} f)$.
- `canonicalFactorOf`: Construction of canonical factorization from cokernel and kernel data.
-/

namespace Exact

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

namespace Galois

/-- The canonical factorization of an arrow `f : X ⟶ Y`:
    `f = q ≫ m` where `m = ker (coker f)` (Mac Lane VIII.1 (2)). -/
structure CanonicalFactorization {X Y : C} (f : X ⟶ Y) where
  cokerObj : C
  p : Y ⟶ cokerObj
  hp : IsCokernel f p
  imageObj : C
  m : imageObj ⟶ Y
  hm : IsKernel m p
  q : X ⟶ imageObj
  fac : q ≫ m = f

/-- Any arrow `f` into an object admitting a cokernel whose cokernel arrow admits a kernel
    has a canonical factorization `f = q ≫ m` with `m = ker (coker f)` (Mac Lane VIII.1 (2)). -/
def canonicalFactorOf {X Y : C} (f : X ⟶ Y)
    {Q : C} (p : Y ⟶ Q) (hp : IsCokernel f p)
    {I : C} (m : I ⟶ Y) (hm : IsKernel m p) : CanonicalFactorization f where
  cokerObj := Q
  p := p
  hp := hp
  imageObj := I
  m := m
  hm := hm
  q := hm.lift f hp.zero_comp
  fac := hm.lift_comm f hp.zero_comp

end Galois

end Exact
