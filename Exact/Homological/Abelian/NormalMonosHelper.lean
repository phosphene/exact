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
Helper lemmas extracting existence of kernels for all monomorphisms
and equalizers for all parallel pairs in abelian categories.
-/

namespace Exact

variable {C : Type u} [Category.{v} C] [Preadditive C]

namespace Abelian

/-- In an abelian category, every monomorphism is a kernel of some arrow. -/
theorem all_monos_kernels [IsAbelian C] : ∀ {A B : C} (μ : A ⟶ B) [IsMono μ],
    ∃ (W : C) (π : B ⟶ W), Nonempty (IsKernel μ π) := by
  intro A B μ hμ
  have normMono := IsAbelian.normal_monos μ
  rcases normMono.is_kernel_of with ⟨W, π, ⟨hK⟩⟩
  exact ⟨W, π, ⟨hK⟩⟩

/-- In an abelian category, equalizers exist for any parallel pair of arrows. -/
theorem equalizers_exist [IsAbelian C] : ∀ {A B : C} (r s : A ⟶ B),
    ∃ (E : C) (eq : E ⟶ A), Nonempty (IsEqualizer eq r s) := by
  intro A B r s
  let eqSub := equalizerOfSub r s
  exact ⟨eqSub.val, eqSub.property.choose, eqSub.property.choose_spec⟩

end Abelian

end Exact
