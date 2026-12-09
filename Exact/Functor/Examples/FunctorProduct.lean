import Exact.Category.Core
import Exact.Category.Product
import Exact.Functor.Core.Prefunctor
import Exact.Functor.Core.Functor

open Exact
open Exact.Category.Product

universe v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄

/-!
# Exact.Functor.Examples.FunctorProduct (Product Functor F × G)

## Conceptual Genealogy
- Samuel Eilenberg & Saunders Mac Lane (1945), Section 4 ("Functors of Two or More Variables", pp. 244–248).
- Given $F : \mathcal{C}_1 \⥤ \mathcal{D}_1$ and $G : \mathcal{C}_2 \⥤ \mathcal{D}_2$,
  the product functor $F \times G : \mathcal{C}_1 \times \mathcal{C}_2 \⥤ \mathcal{D}_1 \times \mathcal{D}_2$.
-/

namespace Exact.Functor.Examples

/-- Given two functors F : C₁ ⥤ D₁ and G : C₂ ⥤ D₂, their product functor F × G : C₁ × C₂ ⥤ D₁ × D₂. -/
def prodFunctor {C₁ : Type u₁} [Category.{v₁} C₁]
    {C₂ : Type u₂} [Category.{v₂} C₂]
    {D₁ : Type u₃} [Category.{v₃} D₁]
    {D₂ : Type u₄} [Category.{v₄} D₂]
    (F : Functor C₁ D₁) (G : Functor C₂ D₂) :
    Functor (C₁ × C₂) (D₁ × D₂) where
  obj X := (F.obj X.1, G.obj X.2)
  map f := ⟨F.map f.fst, G.map f.snd⟩
  map_id X := by
    dsimp [HasId.id]
    congr 1
    · exact F.map_id X.1
    · exact G.map_id X.2
  map_comp f g := by
    dsimp [HasComp.comp]
    congr 1
    · exact F.map_comp f.fst g.fst
    · exact G.map_comp f.snd g.snd

theorem prodFunctor_map_apply {C₁ : Type u₁} [Category.{v₁} C₁]
    {C₂ : Type u₂} [Category.{v₂} C₂]
    {D₁ : Type u₃} [Category.{v₃} D₁]
    {D₂ : Type u₄} [Category.{v₄} D₂]
    (F : Functor C₁ D₁) (G : Functor C₂ D₂)
    {X Y : C₁ × C₂} (f : X ⟶ Y) :
    (prodFunctor F G).map f = ⟨F.map f.fst, G.map f.snd⟩ := rfl

/-- EM45 §4 interaction law for morphisms in product categories:
    (t₁ ≫ t₂) × (η₁ ≫ η₂) = (t₁ × η₁) ≫ (t₂ × η₂). -/
theorem prod_comp_interchange {C₁ : Type u₁} [Category.{v₁} C₁]
    {C₂ : Type u₂} [Category.{v₂} C₂]
    {X₁ Y₁ Z₁ : C₁} (t₁ : X₁ ⟶ Y₁) (t₂ : Y₁ ⟶ Z₁)
    {X₂ Y₂ Z₂ : C₂} (η₁ : X₂ ⟶ Y₂) (η₂ : Y₂ ⟶ Z₂) :
    (show (X₁, X₂) ⟶ (Z₁, Z₂) from ⟨t₁ ≫ t₂, η₁ ≫ η₂⟩) =
      (show (X₁, X₂) ⟶ (Y₁, Y₂) from ⟨t₁, η₁⟩) ≫
      (show (Y₁, Y₂) ⟶ (Z₁, Z₂) from ⟨t₂, η₂⟩) := rfl

end Exact.Functor.Examples
