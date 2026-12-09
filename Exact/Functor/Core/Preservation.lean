import Exact.Category.Core
import Exact.Functor.Core.Prefunctor

universe v1 v2 u1 u2

/-!
# Exact.Functor.Core.Preservation (Functorial Preservation Laws)

## Conceptual Genealogy
- Garrett Birkhoff & Saunders Mac Lane (1941), Chapter VI.5 ("Homomorphisms").
- Saunders Mac Lane (1971), *Categories for the Working Mathematician*, Chapter I.3.

## Methodological Decomposition
Layer 5b & 5c: Atomic preservation laws for identities and composition:
- `PreservesId`: $F(𝟙 X) = 𝟙 (F(X))$.
- `PreservesComp`: $F(f ≫ g) = F(f) ≫ F(g)$.
-/

namespace Exact

section Preservation

variable {C : Type u1} {D : Type u2}

/-- Layer 5b: Atomic identity preservation law. -/
class PreservesId [Quiver.{v1} C] [HasId.{v1} C] [Quiver.{v2} D] [HasId.{v2} D]
    (F : Prefunctor C D) : Prop where
  map_id (X : C) : F.map (𝟙 X) = 𝟙 (F.obj X)

/-- Layer 5c: Atomic composition preservation law. -/
class PreservesComp [Quiver.{v1} C] [HasComp.{v1} C] [Quiver.{v2} D] [HasComp.{v2} D]
    (F : Prefunctor C D) : Prop where
  map_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    F.map (f ≫ g) = F.map f ≫ F.map g

end Preservation

end Exact
