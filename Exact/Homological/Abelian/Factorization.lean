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
`epiMonicFactorization`: In an abelian category, every arrow admits an `EpiMonicFactorization`.
-/

namespace Exact

variable {C : Type u} [Category.{v} C] [Preadditive C]

namespace Abelian

/-- In an abelian category, every arrow admits an `EpiMonicFactorization` (Mac Lane VIII.3 Prop 1). -/
noncomputable def epiMonicFactorization [IsAbelian C] {X Y : C} (f : X ⟶ Y) :
    EpiMonicFactorization f := by
  let Q := HasCokernels.coker f
  let p := HasCokernels.cHom f
  have hp := HasCokernels.is_cokernel f
  let I := HasKernels.ker p
  let m := HasKernels.kHom p
  have hm := HasKernels.is_kernel p
  have hmMono : IsMono m := kernel_is_mono m p hm
  let cf := Galois.canonicalFactorOf f p hp m hm
  let e := cf.q
  have hFac : e ≫ m = f := cf.fac
  have heEpi : IsEpi e := Galois.q_is_epi_of_normal_monos f cf all_monos_kernels equalizers_exist
  let K := HasKernels.ker f
  let k := HasKernels.kHom f
  have hk := HasKernels.is_kernel f
  have hFacKernel : IsKernel k (e ≫ m) := by
    rw [hFac]
    exact hk
  have hke : IsKernel k e := kernelOfCompMono e m hmMono k hFacKernel
  have normEpi := IsAbelian.normal_epis e
  have hEx : ∃ (W : C) (u : W ⟶ X), Nonempty (IsCokernel u e) := normEpi.is_cokernel_of
  let W := Classical.choose hEx
  have hEx' := Classical.choose_spec hEx
  let u := Classical.choose hEx'
  have huNonempty := Classical.choose_spec hEx'
  let huCoker : IsCokernel u e := Classical.choice huNonempty
  have heCoker : IsCokernel k e := cokernelOfKernelComp e k hke u huCoker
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
