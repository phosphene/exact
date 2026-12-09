import Exact.Category.Core
import Exact.Homological.Zero
import Exact.Homological.Preadditive

universe v u

/-!
# Exact.Homological.Biproduct.Core (Mac Lane's Internal Biproduct Diagram)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter VIII.2 ("Additive Categories", pp. 194–198).
Saunders Mac Lane (1963), *Homology*, Chapter IX.1.

## Content
- `Biproduct A B`: Internal 5-tuple $(pt, p_1, p_2, i_1, i_2)$ satisfying:
  - $i_1 ≫ p_1 = 𝟙 A$
  - $i_2 ≫ p_2 = 𝟙 B$
  - $p_1 ≫ i_1 + p_2 ≫ i_2 = 𝟙 pt$
- `HasBinaryBiproducts C`: Class asserting existence of all binary biproducts.
-/

namespace Exact

open Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Mac Lane's internal biproduct diagram in a preadditive category (CWM VIII.2 (2)). -/
structure Biproduct (A B : C) where
  pt : C
  p₁ : pt ⟶ A
  p₂ : pt ⟶ B
  i₁ : A ⟶ pt
  i₂ : B ⟶ pt
  i₁_p₁ : i₁ ≫ p₁ = 𝟙 A
  i₂_p₂ : i₂ ≫ p₂ = 𝟙 B
  total_id : p₁ ≫ i₁ + p₂ ≫ i₂ = 𝟙 pt

/-- A preadditive category has binary biproducts. -/
class HasBinaryBiproducts (C : Type u) [Category.{v} C] [Preadditive C] where
  biprod (A B : C) : Biproduct A B

end Exact
