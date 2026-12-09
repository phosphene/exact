import Exact.Homological.Equalizer.Universal
import Exact.Homological.Equalizer.Kernel
import Exact.Homological.Equalizer.Cokernel

/-!
# Exact.Homological.Equalizer (Root Facade for Equalizers and Coequalizers)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter VIII.1 ("Kernels and Cokernels", p. 191).

Re-exports decomposed equalizer modules:
- `Exact.Homological.Equalizer.Universal`: `IsEqualizer`, `IsCoequalizer`.
- `Exact.Homological.Equalizer.Kernel`: Equalizers as kernels of difference $f - g$.
- `Exact.Homological.Equalizer.Cokernel`: Coequalizers as cokernels of difference $f - g$.
-/
