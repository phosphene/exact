import Exact.Category.Core.Quiver

universe v u

/-!
# Exact.Category.Core.ArrowOps (Identity and Arrow Composition Data)

## Conceptual Genealogy
- Garrett Birkhoff & Saunders Mac Lane (1941), Chapter VI (Brandt groupoids & semigroups).
- Samuel Eilenberg & Saunders Mac Lane (1945), Section 2 ("Categories").
- Saunders Mac Lane (1971), *Categories for the Working Mathematician*, Chapter I.1.

## Content
- Layer 1a: Atomic identity morphism assignment (`HasId`, `𝟙`).
- Layer 1b: Atomic arrow composition in diagrammatic order (`HasComp`, `≫`).
-/

namespace Exact

/-- Layer 1a: Atomic identity morphism assignment. -/
class HasId (obj : Type u) [Quiver.{v} obj] where
  id (X : obj) : X ⟶ X

notation "𝟙" => HasId.id
def id_ (obj : Type u) [Quiver.{v} obj] [HasId.{v} obj] (X : obj) : X ⟶ X := 𝟙 X

/-- Layer 1b: Atomic arrow composition in diagrammatic order. -/
class HasComp (obj : Type u) [Quiver.{v} obj] where
  comp {X Y Z : obj} : (X ⟶ Y) → (Y ⟶ Z) → (X ⟶ Z)

infixr:80 " ≫ " => HasComp.comp
infixr:80 " >> " => HasComp.comp

end Exact
