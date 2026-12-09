import Exact.Category.Product.Basic
import Exact.Category.Product.Projections
import Exact.Category.Product.Bifunctor
import Exact.Category.Product.Factorization

/-!
# Exact.Category.Product (Root Facade for Product Categories & Bifunctors)

## Conceptual Genealogy
- Samuel Eilenberg & Saunders Mac Lane (1945), Section 4 ("Functors of Two Variables", pp. 244–248).
- Saunders Mac Lane (1971), *Categories for the Working Mathematician*, Chapter II.3.

Re-exports decomposed Product micro-modules:
- `Exact.Category.Product.Basic`: `ProdHom`, product category instance.
- `Exact.Category.Product.Projections`: `fstFunctor`, `sndFunctor`.
- `Exact.Category.Product.Bifunctor`: `Bifunctor`, `fixSecond`, `fixFirst`.
- `Exact.Category.Product.Factorization`: `bifunctor_factorization`, `bifunctor_factorization_alt`.
-/
