import Exact.Homological.Abelian
import Exact.Model.FinVect.ZeroBiproduct
import Exact.Model.FinVect.NormalForm
import Exact.Model.FinVect.NormalTransportMono
import Exact.Model.FinVect.NormalTransportEpi

/-!
# Exact.Model.FinVect.Abelian (Computable `IsAbelian (FinVect p)` Instance)

Equips `FinVect p` (for any prime modulus `p` with `IsPrimeMod p`) with computable
`HasKernels`, `HasCokernels`, and full `IsAbelian` instances via `computeNormalForm`.
-/

namespace Exact.Model.FinVect

open Exact
open Exact.Model

variable {p : Nat} [ZMod.IsPrimeMod p]

instance instHasKernelsFinVect : HasKernels (FinVect p) where
  ker {X _} f := ⟨X.dim - (computeNormalForm f).r⟩
  kHom {X _} f :=
    let nf := computeNormalForm f
    canonKerHom X.dim nf.r ≫ nf.P.inv
  is_kernel {_ _} f :=
    let nf := computeNormalForm f
    kernelTransport nf.P nf.Q nf.fac (canonProj_isKernel nf.hrM nf.hrN)

instance instHasCokernelsFinVect : HasCokernels (FinVect p) where
  coker {_ Y} f := ⟨Y.dim - (computeNormalForm f).r⟩
  cHom {_ Y} f :=
    let nf := computeNormalForm f
    nf.Q.inv ≫ canonCokerHom Y.dim nf.r
  is_cokernel {_ _} f :=
    let nf := computeNormalForm f
    cokernelTransport nf.P nf.Q nf.fac (canonProj_isCokernel nf.hrM nf.hrN)

instance instIsAbelianFinVect : IsAbelian (FinVect p) where
  normal_monos {_ _} m _ := by
    let nf := computeNormalForm m
    exact normalMonoOfFac nf.hrM nf.hrN nf.P nf.Q m nf.fac
  normal_epis {_ _} e _ := by
    let nf := computeNormalForm e
    exact normalEpiOfFac nf.hrM nf.hrN nf.P nf.Q e nf.fac

end Exact.Model.FinVect
