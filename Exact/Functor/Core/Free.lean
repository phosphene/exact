import Exact.Category.Core
import Exact.Syntax.Free
import Exact.Functor.Core.Prefunctor
import Exact.Functor.Core.Functor

universe u v u1 v1

/-!
# Exact.Functor.Core.Free (Universal Evaluation of Free Categories)

## Conceptual Genealogy
- Saunders Mac Lane (1971), *Categories for the Working Mathematician*, Chapter II.7 ("Free Categories").

## Methodological Decomposition
Formalizes the universal extension of quiver morphisms to functors on free categories:
- `evalFreePath`: Path evaluation homomorphism into any target category.
- `evalFree_comp`: Functorial preservation of path concatenation.
- `evalFreeFunctor`: The unique extension functor `FreeCat G ⥤ C`.
-/

namespace Exact

section FreeEval

variable {G : Type u} [Quiver.{v} G] {C : Type u1} [Category.{v1} C]

/-- Canonical evaluation of paths under a Prefunctor into any Category. -/
def evalFreePath (F : Prefunctor G C) {X Y : G} : Path X Y → (F.obj X ⟶ F.obj Y)
  | .nil => 𝟙 (F.obj X)
  | .cons e p => F.map e ≫ evalFreePath F p

theorem evalFree_comp (F : Prefunctor G C) : ∀ {X Y Z : G} (p : Path X Y) (q : Path Y Z),
    evalFreePath F (Path.append p q) = evalFreePath F p ≫ evalFreePath F q
  | _, _, _, .nil, q => by
    dsimp [Path.append, evalFreePath]
    rw [IsLeftUnital.id_comp]
  | _, _, _, .cons e p, q => by
    dsimp [Path.append, evalFreePath]
    rw [evalFree_comp F p q, IsAssociative.assoc]

/-- Universal Extension (Mac Lane II.7):
    Any quiver morphism extends uniquely to a functor on the free category. -/
def evalFreeFunctor (F : Prefunctor G C) : Functor (FreeCat G) C where
  obj X := F.obj X.as
  map p := evalFreePath F p
  map_id _ := rfl
  map_comp f g := evalFree_comp F f g

end FreeEval

end Exact
