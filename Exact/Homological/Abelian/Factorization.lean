import Exact.Category.Core
import Exact.Category.Morphism
import Exact.Homological.Zero
import Exact.Homological.Kernel
import Exact.Homological.Preadditive
import Exact.Homological.Galois
import Exact.Homological.Abelian.Core
import Exact.Homological.Abelian.FactorizationData
import Exact.Homological.Abelian.KernelCompMono
import Exact.Homological.Abelian.CokernelOfKernelComp
import Exact.Homological.Abelian.NormalMonosHelper

universe v u

/-!
# Exact.Homological.Abelian.Factorization (Epi-Monic Canonical Factorization Existence)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter VIII.3 ("Abelian Categories", pp. 199–200, Proposition 1).

## Content
`epiMonicFactorization`: In an abelian category, every arrow computably admits an
`EpiMonicFactorization` without `Classical.choice`.
-/

namespace Exact

variable {C : Type u} [Category.{v} C] [Preadditive C]

namespace Abelian

/-- In an abelian category, every arrow computably admits an `EpiMonicFactorization`
    (Mac Lane VIII.3 Prop 1). -/
def epiMonicFactorization [IsAbelian C] {X Y : C} (f : X ⟶ Y) :
    EpiMonicFactorization f := by
  let Q := HasCokernels.coker f
  let p := HasCokernels.cHom f
  let hp := HasCokernels.is_cokernel f
  let I := HasKernels.ker p
  let m := HasKernels.kHom p
  let hm := HasKernels.is_kernel p
  have hmMono : IsMono m := kernel_is_mono m p hm
  let cf := Galois.canonicalFactorOf f p hp m hm
  let e := cf.q
  have hFac : e ≫ m = f := cf.fac
  have heEpi : IsEpi e := Galois.q_is_epi_of_normal_monos f cf all_monos_kernels equalizers_exist
  let K := HasKernels.ker f
  let k := HasKernels.kHom f
  let hk := HasKernels.is_kernel f
  let hFacKernel : IsKernel k (e ≫ m) := by
    rw [hFac]
    exact hk
  let hke : IsKernel k e := kernelOfCompMono e m hmMono k hFacKernel
  let huCoker : IsCokernel (HasKernels.kHom e) e := IsAbelian.normal_epis e
  let heCoker : IsCokernel k e := cokernelOfKernelComp e k hke (HasKernels.kHom e) huCoker
  exact {
    imObj := I
    m := m
    hmMono := hmMono
    e := e
    heEpi := heEpi
    fac := hFac
    cokerObj := Q
    p := p
    hp := hp
    hmKer := hm
    kerObj := K
    k := k
    hk := hk
    heCoker := heCoker
  }

end Abelian

end Exact
