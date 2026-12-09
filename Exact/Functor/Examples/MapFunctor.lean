import Exact.Category.Core
import Exact.Category.Core.Op
import Exact.Category.TypeCat
import Exact.Category.Product
import Exact.Functor.Core.Prefunctor
import Exact.Functor.Core.Functor

open Exact
open Exact.Category.Product

universe u

/-!
# Exact.Functor.Examples.MapFunctor (The Function Space Bifunctor Map)

## Conceptual Genealogy
- Samuel Eilenberg & Saunders Mac Lane (1945), Section 4 ("Examples of Functors", eq. 4.1, pp. 243–244).
- The mapping space bifunctor $\operatorname{Map}(X, Y) = Y^X$ on $\mathbf{Type}^{\text{op}} \times \mathbf{Type} \⥤ \mathbf{Type}$.
-/

namespace Exact.Functor.Examples

/-- EM45 §4, eq (4.1): Map(X, Y) = Y^X = X → Y.
    Contravariant in X, covariant in Y: [Map(φ, ψ)] f = ψ ∘ f ∘ φ. -/
def mapFunctor : Functor (Op (Type u) × Type u) (Type u) where
  obj P := P.1.unop → P.2
  map f := fun h => f.snd ∘ h ∘ (show _ → _ from f.fst)
  map_id X := by
    funext h
    funext x
    rfl
  map_comp f g := by
    funext h
    funext x
    rfl

/-- EM45 §4 (p. 244) composition verification:
    Map(F ≫ G) = Map(F) ≫ Map(G) in Type u. -/
theorem mapFunctor_comp_apply {P Q R : Op (Type u) × Type u}
    (f : P ⟶ Q) (g : Q ⟶ R) (h : P.1.unop → P.2) :
    mapFunctor.map (f ≫ g) h = (mapFunctor.map f ≫ mapFunctor.map g) h := by
  rfl

end Exact.Functor.Examples
