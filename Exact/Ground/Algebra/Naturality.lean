import Exact.Ground.Algebra.Naturality.Module.Core
import Exact.Ground.Algebra.Naturality.Module.LinearMap
import Exact.Ground.Algebra.Naturality.Module.Category
import Exact.Ground.Algebra.Naturality.Module.Regular
import Exact.Ground.Algebra.Naturality.Conjugate.Core
import Exact.Ground.Algebra.Naturality.Conjugate.Module
import Exact.Ground.Algebra.Naturality.Conjugate.Contravariance
import Exact.Ground.Algebra.Naturality.Conjugate.Iterated
import Exact.Ground.Algebra.Naturality.Conjugate.Evaluation
import Exact.Ground.Algebra.Naturality.Invariance.RingArithmetic
import Exact.Ground.Algebra.Naturality.Invariance.Bilinear
import Exact.Ground.Algebra.Naturality.Invariance.Homothety
import Exact.Ground.Algebra.Naturality.Invariance.NonNaturality

/-!
# Exact.Ground.Algebra.Naturality (Root Facade)

## Conceptual Genealogy
- **Source:** Garrett Birkhoff & Saunders Mac Lane (1941), *A Survey of Modern Algebra*,
  Chapters I, II, VII;
  Samuel Eilenberg & Saunders Mac Lane (1945), "General Theory of Natural Equivalences",
  Transactions of the AMS, Vol. 58, No. 2, pp. 231–294.

## Methodological Role
Serves as the root import and unified facade for the grounded algebra of naturality:
- **Module:** Minimal `Module R M`, `LinearMap R M N`, composition `compLinear`, and `regularModule`.
- **Conjugate:** Conjugate space `Conjugate R M = LinearMap R M R`, induced mapping `inducedConjugate`,
  contravariance laws, iterated conjugate `IteratedConjugate R M`, canonical evaluation `tau R M x`,
  and Mac Lane's naturality commutation theorem `tau_naturality` (eq. 3, p. 233).
- **Invariance:** Bilinear forms `BilinearForm R M`, endomorphism invariance `IsInvariant`,
  scalar homotheties `homothety R M r`, and Mac Lane's Footnote 2 theorem
  `homothety_two_invariant_scale_three` proving 3 * B(x, y) = 0.
-/
