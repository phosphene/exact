import Exact.Category.Core

universe v u

/-!
# Exact.Homological.Biproduct.Universal (Binary Products and Coproducts)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter III.4 ("Products and Coproducts", pp. 68–72).

## Content
- `IsProduct A B P p₁ p₂`: Universal property of a categorical binary product.
- `IsCoproduct A B Q i₁ i₂`: Universal property of a categorical binary coproduct.
-/

namespace Exact

variable {C : Type u} [Category.{v} C]

/-- The universal property of a categorical binary product of `A` and `B`. -/
structure IsProduct (A B : C) (P : C) (p₁ : P ⟶ A) (p₂ : P ⟶ B) where
  lift {D : C} (f₁ : D ⟶ A) (f₂ : D ⟶ B) : D ⟶ P
  lift_p₁ {D : C} (f₁ : D ⟶ A) (f₂ : D ⟶ B) : lift f₁ f₂ ≫ p₁ = f₁
  lift_p₂ {D : C} (f₁ : D ⟶ A) (f₂ : D ⟶ B) : lift f₁ f₂ ≫ p₂ = f₂
  uniq {D : C} (f₁ : D ⟶ A) (f₂ : D ⟶ B) (h : D ⟶ P) :
    h ≫ p₁ = f₁ → h ≫ p₂ = f₂ → h = lift f₁ f₂

/-- The universal property of a categorical binary coproduct of `A` and `B`. -/
structure IsCoproduct (A B : C) (Q : C) (i₁ : A ⟶ Q) (i₂ : B ⟶ Q) where
  desc {Z : C} (g₁ : A ⟶ Z) (g₂ : B ⟶ Z) : Q ⟶ Z
  i₁_desc {Z : C} (g₁ : A ⟶ Z) (g₂ : B ⟶ Z) : i₁ ≫ desc g₁ g₂ = g₁
  i₂_desc {Z : C} (g₁ : A ⟶ Z) (g₂ : B ⟶ Z) : i₂ ≫ desc g₁ g₂ = g₂
  uniq {Z : C} (g₁ : A ⟶ Z) (g₂ : B ⟶ Z) (k : Q ⟶ Z) :
    i₁ ≫ k = g₁ → i₂ ≫ k = g₂ → k = desc g₁ g₂

end Exact
