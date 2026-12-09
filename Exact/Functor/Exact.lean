import Exact.Functor.Exact.Additive
import Exact.Functor.Exact.LeftExact

/-!
# Exact.Functor.Exact (Root Facade for Additive and Exact Functors)

## Conceptual Genealogy
- Saunders Mac Lane (1963), *Homology*, Chapter II & XII.
- Saunders Mac Lane (1971), *Categories for the Working Mathematician*, Chapter VIII.1 & VIII.3.

Re-exports exactness and additivity classes:
- `Exact.Functor.Exact.Additive`: `IsAdditive`, `map_zero`.
- `Exact.Functor.Exact.LeftExact`: `PreservesKernels`, `PreservesCokernels`, `IsExactFunctor`.
-/
