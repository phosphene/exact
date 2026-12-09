import Exact.Category.Core
import Exact.Functor.Core.Prefunctor
import Exact.Functor.Core.Preservation

universe v1 v2 u1 u2

/-!
# Exact.Functor.Core.Functor (Complete Mac Lane Functor)

## Conceptual Genealogy
- Samuel Eilenberg & Saunders Mac Lane (1945), Section 3 ("Functors", pp. 241–244).
- Saunders Mac Lane (1971), *Categories for the Working Mathematician*, Chapter I.3.

## Methodological Decomposition
Layer 5d: Complete Functor structure assembling `Prefunctor`, `PreservesId`, and `PreservesComp`.
Equipped with canonical `PreservesId` and `PreservesComp` instances.
-/

namespace Exact

section FunctorDef

variable (C : Type u1) (D : Type u2)
variable [Quiver.{v1} C] [HasId.{v1} C] [HasComp.{v1} C]
variable [Quiver.{v2} D] [HasId.{v2} D] [HasComp.{v2} D]

/-- Layer 5d: Complete Functor structure assembled from Prefunctor and preservation laws. -/
structure Functor extends Prefunctor C D where
  map_id (X : C) : map (𝟙 X) = 𝟙 (obj X)
  map_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    map (f ≫ g) = map f ≫ map g

instance (F : Functor C D) : PreservesId F.toPrefunctor where
  map_id := F.map_id

instance (F : Functor C D) : PreservesComp F.toPrefunctor where
  map_comp := F.map_comp

end FunctorDef

end Exact
