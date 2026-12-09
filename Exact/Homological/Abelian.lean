import Exact.Homological.Abelian.Core
import Exact.Homological.Abelian.Iso
import Exact.Homological.Abelian.KernelCompMono
import Exact.Homological.Abelian.CokernelOfKernelComp
import Exact.Homological.Abelian.KernelOfCokernelComp
import Exact.Homological.Abelian.NormalMonosHelper
import Exact.Homological.Abelian.FactorizationData
import Exact.Homological.Abelian.Factorization
import Exact.Homological.Abelian.UniversalMediator
import Exact.Homological.Abelian.FirstIso

/-!
# Exact.Homological.Abelian (Root Facade for Abelian Categories)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter VIII.3 ("Abelian Categories", pp. 198–202).
David A. Buchsbaum (1955), "Exact categories and duality".
Alexander Grothendieck (1957), "Sur quelques points d'algèbre homologique" (Tôhoku Math. J.).

Re-exports decomposed Abelian modules:
- `Exact.Homological.Abelian.Core`: `HasKernels`, `HasCokernels`, `IsAbelian`.
- `Exact.Homological.Abelian.Iso`: `equalizerOfSub`, `iso_of_mono_epi`.
- `Exact.Homological.Abelian.KernelCompMono`: `kernelOfCompMono`.
- `Exact.Homological.Abelian.CokernelOfKernelComp`: `cokernelOfKernelComp`.
- `Exact.Homological.Abelian.NormalMonosHelper`: `all_monos_kernels`, `equalizers_exist`.
- `Exact.Homological.Abelian.FactorizationData`: `EpiMonicFactorization`.
- `Exact.Homological.Abelian.Factorization`: `epiMonicFactorization`.
- `Exact.Homological.Abelian.UniversalMediator`: `prop1_mediator`, `prop1_mediator_unique`.
- `Exact.Homological.Abelian.FirstIso`: `coimage_iso_image`.
-/
