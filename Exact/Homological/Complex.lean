import Exact.Homological.Complex.Slice
import Exact.Homological.Complex.Inclusion
import Exact.Homological.Complex.LeftHomology
import Exact.Homological.Complex.RightHomology
import Exact.Homological.Complex.Comparison
import Exact.Homological.Complex.Morphism
import Exact.Homological.Complex.Category
import Exact.Homological.Complex.InducedCycles
import Exact.Homological.Complex.InducedHomology
import Exact.Homological.Complex.Functor

/-!
# Exact.Homological.Complex (Root Facade for Chain Complexes and Homology Functors)

## Conceptual Genealogy
- Samuel Eilenberg & Saunders Mac Lane (1945), "General Theory of Natural Equivalences" (§3–5).
- Saunders Mac Lane (1963), *Homology*, Chapter II ("Additive Categories & Complexes") and
  Chapter XII ("Abelian Categories & Subquotients").
- Saunders Mac Lane (1971), *Categories for the Working Mathematician*, Chapter VIII.3–4.

Re-exports decomposed complex and homology micro-modules:
- `Exact.Homological.Complex.Slice`: 3-term complex slice $A \xrightarrow{d_1} B \xrightarrow{d_2} C$.
- `Exact.Homological.Complex.Inclusion`: Monic boundary-to-cycle inclusion $\kappa : \operatorname{im} d_1 \hookrightarrow \ker d_2$.
- `Exact.Homological.Complex.LeftHomology`: Left homology subquotient $H^L = \operatorname{coker} \kappa$.
- `Exact.Homological.Complex.RightHomology`: Right homology subquotient $H^R = \ker \bar{d}_2$.
- `Exact.Homological.Complex.Comparison`: Canonical comparison homomorphism $\omega : H^L \longrightarrow H^R$.
- `Exact.Homological.Complex.Morphism`: Morphisms of complex slices (commuting ladders).
- `Exact.Homological.Complex.Category`: Category instance on `ComplexSlice C`.
- `Exact.Homological.Complex.InducedCycles`: Induced actions on cycles $Z(f)$ and boundaries $B(f)$.
- `Exact.Homological.Complex.InducedHomology`: Induced morphism on homology $H(f) : H(S) \longrightarrow H(S')$.
- `Exact.Homological.Complex.Functor`: The Homology Functor $H^L : \mathbf{Comp}_3(C) \⥤ C$.
-/
