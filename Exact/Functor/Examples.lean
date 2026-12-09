import Exact.Functor.Examples.PowerCovariant
import Exact.Functor.Examples.PowerContravariant
import Exact.Functor.Examples.CartesianProduct
import Exact.Functor.Examples.MapFunctor
import Exact.Functor.Examples.FunctorProduct

/-!
# Exact.Functor.Examples (Root Facade for Eilenberg-Mac Lane 1945 §4 Examples)

## Conceptual Genealogy
- Samuel Eilenberg & Saunders Mac Lane (1945), Section 4 ("Examples of Functors", pp. 243–248).

Re-exports foundational functor examples from the 1945 paper:
- `Exact.Functor.Examples.PowerCovariant`: Direct image power functor $P^+$.
- `Exact.Functor.Examples.PowerContravariant`: Inverse image power functor $P^-$.
- `Exact.Functor.Examples.CartesianProduct`: Cartesian product bifunctor $(- \times -)$ on $\mathbf{Type}$.
- `Exact.Functor.Examples.MapFunctor`: Function space bifunctor $\operatorname{Map}(X, Y) = Y^X$.
- `Exact.Functor.Examples.FunctorProduct`: Product of two functors $F \times G$.
-/
