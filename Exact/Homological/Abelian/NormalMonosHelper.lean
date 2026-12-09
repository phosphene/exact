import Exact.Category.Core
import Exact.Category.Morphism
import Exact.Homological.Zero
import Exact.Homological.Kernel
import Exact.Homological.Equalizer
import Exact.Homological.Abelian.Core
import Exact.Homological.Abelian.Iso

universe v u

/-!
# Exact.Homological.Abelian.NormalMonosHelper (Axiom AB2 Helpers)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter VIII.3 ("Abelian Categories", pp. 198–202).

## Content
Helper lemmas extracting kernels for all monomorphisms and equalizers for all parallel pairs
in abelian categories without `Classical.choice`.
-/

namespace Exact

variable {C : Type u} [Category.{v} C] [Preadditive C]

namespace Abelian

/-- In an abelian category, every monomorphism is the kernel of its cokernel. -/
theorem all_monos_kernels [IsAbelian C] : ∀ {A B : C} (μ : A ⟶ B) [IsMono μ],
    ∃ (W : C) (π : B ⟶ W), Nonempty (IsKernel μ π) := fun μ _ =>
  ⟨HasCokernels.coker μ, HasCokernels.cHom μ, ⟨IsAbelian.normal_monos μ⟩⟩

/-- In an abelian category, equalizers exist for any parallel pair of arrows via `ker (r - s)`. -/
theorem equalizers_exist [IsAbelian C] : ∀ {A B : C} (r s : A ⟶ B),
    ∃ (E : C) (eq : E ⟶ A), Nonempty (IsEqualizer eq r s) := fun r s =>
  ⟨HasKernels.ker (r - s), HasKernels.kHom (r - s),
    ⟨equalizerOfKernelSub (HasKernels.kHom (r - s)) r s (HasKernels.is_kernel (r - s))⟩⟩

end Abelian

end Exact
