import Exact.Category.Core
import Exact.Category.Morphism
import Exact.Homological.Zero
import Exact.Homological.Kernel

universe v u

/-!
# Exact.Homological.Abelian.Factorization.Data (Epi-Monic Factorization Structure)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter VIII.3 ("Abelian Categories", pp. 199–200, Proposition 1).

## Content
`EpiMonicFactorization`: The canonical factorization `f = e ≫ m` with `m = ker (coker f)`
and `e = coker (ker f)` in an abelian category.
-/

namespace Exact

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

namespace Abelian

/-- **Proposition 1 Factorization (Mac Lane VIII.3, p. 199):**
    In an abelian category, every arrow `f : X ⟶ Y` has a factorization
    `f = e ≫ m` with `m` monic, `e` epic, `m = ker (coker f)`, and `e = coker (ker f)`. -/
structure EpiMonicFactorization {X Y : C} (f : X ⟶ Y) where
  imObj : C
  m : imObj ⟶ Y
  hmMono : IsMono m
  e : X ⟶ imObj
  heEpi : IsEpi e
  fac : e ≫ m = f
  cokerObj : C
  p : Y ⟶ cokerObj
  hp : IsCokernel f p
  hmKer : IsKernel m p
  kerObj : C
  k : kerObj ⟶ X
  hk : IsKernel k f
  heCoker : IsCokernel k e

end Abelian

end Exact
