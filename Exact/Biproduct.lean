import Exact.Category
import Exact.Zero

universe v u

/-!
# Exact.Biproduct (Binary Biproducts & Direct Sums)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter VIII.2 ("Additive Categories", pp. 194–198).

## Mathematical Structure
In a category with zero morphisms, a **binary biproduct** of two objects `A` and `B`
is a diagram consisting of an object `A ⊕ B` together with:
- Projections `p₁ : A ⊕ B ⟶ A` and `p₂ : A ⊕ B ⟶ B`
- Injections `i₁ : A ⟶ A ⊕ B` and `i₂ : B ⟶ A ⊕ B`
satisfying:
1. `i₁ ≫ p₁ = 𝟙 A`
2. `i₂ ≫ p₂ = 𝟙 B`
3. `i₁ ≫ p₂ = 0`
4. `i₂ ≫ p₁ = 0`
5. In an additive category: `p₁ ≫ i₁ + p₂ ≫ i₂ = 𝟙 (A ⊕ B)`.

A biproduct is simultaneously a categorical product and a categorical coproduct.
-/

namespace Exact

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- The structure of a binary biproduct diagram in a category with zero morphisms. -/
structure Biproduct (A B : C) where
  pt : C
  i₁ : A ⟶ pt
  i₂ : B ⟶ pt
  p₁ : pt ⟶ A
  p₂ : pt ⟶ B
  i₁_p₁ : i₁ ≫ p₁ = 𝟙 A
  i₂_p₂ : i₂ ≫ p₂ = 𝟙 B
  i₁_p₂ : i₁ ≫ p₂ = HasZeroMorphisms.zeroMap A B
  i₂_p₁ : i₂ ≫ p₁ = HasZeroMorphisms.zeroMap B A

/-- Category has binary biproducts. -/
class HasBinaryBiproducts (C : Type u) [Category.{v} C] [HasZeroMorphisms C] where
  biprod (A B : C) : Biproduct A B

end Exact
