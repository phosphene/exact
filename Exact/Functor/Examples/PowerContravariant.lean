import Exact.Category.Core
import Exact.Category.Core.Op
import Exact.Category.TypeCat
import Exact.Functor.Core.Prefunctor
import Exact.Functor.Core.Functor

open Exact

universe u

/-!
# Exact.Functor.Examples.PowerContravariant (The Contravariant Power Functor P⁻)

## Conceptual Genealogy
- Samuel Eilenberg & Saunders Mac Lane (1945), Section 4 ("Examples of Functors", p. 243).
- Inverse image functor $P^- : \mathbf{Type}^{\text{op}} \⥤ \mathbf{Type}$ sending $S \mapsto \mathcal{P}(S)$
  and $f \mapsto (B \mapsto f^{-1}(B) = B \circ f)$.
-/

namespace Exact.Functor.Examples

/-- Inverse image mapping on subsets: P⁻(f)(B) = { x | f x ∈ B } = B ∘ f. -/
def powerContraMap {X Y : Type u} (f : X ⟶ Y) (B : Y → Prop) : X → Prop :=
  fun x => B (f x)

theorem powerContraMap_id (X : Type u) :
    powerContraMap (𝟙 X) = (𝟙 (X → Prop) : (X → Prop) ⟶ (X → Prop)) := by
  funext B
  funext x
  rfl

theorem powerContraMap_comp {X Y Z : Type u} (f : X ⟶ Y) (g : Y ⟶ Z) :
    powerContraMap (f ≫ g) = (powerContraMap g ≫ powerContraMap f : (Z → Prop) ⟶ (X → Prop)) := by
  funext C
  funext x
  rfl

/-- The contravariant power functor P⁻ : (Op (Type u)) ⥤ Type u (EM45 §4, p. 243). -/
def powerContraFunctor : Functor (Op (Type u)) (Type u) where
  obj X := X.unop → Prop
  map {X Y} f := powerContraMap (show Y.unop ⟶ X.unop from f)
  map_id X := by
    funext B
    funext x
    rfl
  map_comp {X Y Z} f g := by
    funext C
    funext x
    rfl

end Exact.Functor.Examples
