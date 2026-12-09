import Exact.Homological.Biproduct.Universal
import Exact.Homological.Biproduct.Core
import Exact.Homological.Biproduct.Orthogonal
import Exact.Homological.Biproduct.Product
import Exact.Homological.Biproduct.Coproduct

/-!
# Exact.Homological.Biproduct (Root Facade for Binary Biproducts)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter VIII.2 ("Additive Categories", pp. 194–198).

Re-exports decomposed biproduct modules:
- `Exact.Homological.Biproduct.Universal`: `IsProduct`, `IsCoproduct`.
- `Exact.Homological.Biproduct.Core`: `Biproduct`, `HasBinaryBiproducts`.
- `Exact.Homological.Biproduct.Orthogonal`: Derived orthogonality $i_1 p_2 = 0$, $i_2 p_1 = 0$.
- `Exact.Homological.Biproduct.Product`: Biproduct induces categorical products.
- `Exact.Homological.Biproduct.Coproduct`: Biproduct induces categorical coproducts.
-/
