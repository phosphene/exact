import Exact.Functor.Representable.Covariant
import Exact.Functor.Representable.Contravariant
import Exact.Functor.Representable.Bifunctor

/-!
# Exact.Functor.Representable (Root Facade for Representable Hom-Functors)

## Conceptual Genealogy
- Samuel Eilenberg & Saunders Mac Lane (1945), Section 4 ("Functors of Two Variables", pp. 244–248).
- Saunders Mac Lane (1971), *Categories for the Working Mathematician*, Chapter II.3 & III.2.

Re-exports representable Hom-functors:
- `Exact.Functor.Representable.Covariant`: $h^X = \operatorname{Hom}(X, -)$.
- `Exact.Functor.Representable.Contravariant`: $h_Y = \operatorname{Hom}(-, Y)$.
- `Exact.Functor.Representable.Bifunctor`: $\operatorname{Hom}(-, -) : C^{\text{op}} \times C \⥤ \mathbf{Type}$.
-/
