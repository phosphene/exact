import Exact.Homological.Preadditive.Core
import Exact.Homological.Preadditive.Group
import Exact.Homological.Preadditive.Bilinear
import Exact.Homological.Preadditive.Difference

/-!
# Exact.Homological.Preadditive (Root Facade for Ab-Categories)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter I.8 ("Ab-Categories", p. 28) and
Chapter VIII.2 ("Additive Categories", pp. 194–198).

Re-exports decomposed preadditive modules:
- `Exact.Homological.Preadditive.Core`: `Preadditive C` typeclass axioms.
- `Exact.Homological.Preadditive.Group`: Hom-set abelian group projections and properties.
- `Exact.Homological.Preadditive.Bilinear`: Bilinear composition, zero absorption, `HasZeroMorphisms`.
- `Exact.Homological.Preadditive.Difference`: Subtraction algebra, distributivity, `f - g = 0 ↔ f = g`.
-/
