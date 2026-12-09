import Exact.Category.Core
import Exact.Category.TypeCat
import Exact.Category.Product
import Exact.Functor.Core.Prefunctor
import Exact.Functor.Core.Functor

open Exact
open Exact.Category.Product

universe u

/-!
# Exact.Functor.Examples.CartesianProduct (Cartesian Product Bifunctor)

## Conceptual Genealogy
- Samuel Eilenberg & Saunders Mac Lane (1945), Section 4 ("Examples of Functors", p. 243).
- The cartesian product bifunctor $(- \times -) : \mathbf{Type} \times \mathbf{Type} \⥤ \mathbf{Type}$.
- The interchange law: $(t_2 \circ t_1) \times (\eta_2 \circ \eta_1) = (t_2 \times \eta_2) \circ (t_1 \times \eta_1)$.
-/

namespace Exact.Functor.Examples

/-- EM45 §4: Cartesian product bifunctor on Type u × Type u ⥤ Type u. -/
def cartesianProdFunctor : Functor (Type u × Type u) (Type u) where
  obj P := P.1 × P.2
  map f := fun p => (f.fst p.1, f.snd p.2)
  map_id X := by
    funext p
    rfl
  map_comp f g := by
    funext p
    rfl

/-- EM45 §4 (p. 243) interchange law:
    (t₂ ≫ t₁) × (η₂ ≫ η₁) = (t₁ × η₁) ≫ (t₂ × η₂). -/
theorem cartesian_prod_comp_interchange
    {X₁ Y₁ Z₁ : Type u} (t₁ : X₁ ⟶ Y₁) (t₂ : Y₁ ⟶ Z₁)
    {X₂ Y₂ Z₂ : Type u} (η₁ : X₂ ⟶ Y₂) (η₂ : Y₂ ⟶ Z₂) :
    (cartesianProdFunctor.map (show (X₁, X₂) ⟶ (Z₁, Z₂) from ⟨t₁ ≫ t₂, η₁ ≫ η₂⟩)) =
      (cartesianProdFunctor.map (show (X₁, X₂) ⟶ (Y₁, Y₂) from ⟨t₁, η₁⟩)) ≫
      (cartesianProdFunctor.map (show (Y₁, Y₂) ⟶ (Z₁, Z₂) from ⟨t₂, η₂⟩)) := by
  funext p
  rfl

end Exact.Functor.Examples
