import Exact.Homological.Zero.Extrema
import Exact.Homological.Zero.NullObject
import Exact.Homological.Zero.Morphism

/-!
# Exact.Homological.Zero (Root Facade for Null Objects and Zero Morphisms)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
- Chapter I.5 ("Monics, Epis, and Zeros", pp. 19–21)
- Chapter VIII.1 ("Kernels and Cokernels", p. 190)

Re-exports decomposed zero modules:
- `Exact.Homological.Zero.Extrema`: Initial and terminal objects, unique morphisms, and isomorphisms.
- `Exact.Homological.Zero.NullObject`: Null objects, independence theorem, and `HasZeroObject`.
- `Exact.Homological.Zero.Morphism`: Zero morphisms, `HasZeroMorphisms`, and canonical functorial induction.
-/
