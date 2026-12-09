import Exact.Category.Core
import Exact.Category.Morphism
import Exact.Homological.Zero
import Exact.Homological.Kernel
import Exact.Homological.Equalizer
import Exact.Homological.Abelian.Core

universe v u

/-!
# Exact.Homological.Abelian.Iso (Monic + Epic Implies Isomorphism)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter VIII.3 ("Abelian Categories", p. 199).

## Content
- `equalizerOfSub`: Computable equalizers in an abelian category via kernels of difference.
- `isoOfMonoEpi`: Computable witness-preserving isomorphism `{ iso : Iso C X Y // iso.hom = f }`.
- `iso_of_mono_epi`: Nonemptiness corollary.
-/

namespace Exact

variable {C : Type u} [Category.{v} C] [Preadditive C]

namespace Abelian

/-- In an abelian category, equalizers exist for any parallel pair of arrows,
    constructed computably via the kernel of their difference (Mac Lane VIII.1 & VIII.3). -/
def equalizerOfSub [IsAbelian C] {X Y : C} (r s : X ⟶ Y) :
    { E : C // ∃ (e : E ⟶ X), Nonempty (IsEqualizer e r s) } := by
  let K := HasKernels.ker (r - s)
  let k := HasKernels.kHom (r - s)
  have hk := HasKernels.is_kernel (r - s)
  have he : IsEqualizer k r s := equalizerOfKernelSub k r s hk
  exact ⟨K, k, ⟨he⟩⟩

/-- **Fundamental Theorem (Mac Lane VIII.3, p. 199):**
    In an abelian category, any arrow that is both monic and epic is computably invertible,
    preserving the exact forward arrow `iso.hom = f`. -/
def isoOfMonoEpi [IsAbelian C] {X Y : C} (f : X ⟶ Y) [hm : IsMono f] [he : IsEpi f] :
    { iso : Iso C X Y // iso.hom = f } := by
  let hk : IsKernel f (HasCokernels.cHom f) := IsAbelian.normal_monos f
  have hZero : HasCokernels.cHom f = HasZeroMorphisms.zeroMap Y (HasCokernels.coker f) := by
    apply he.cancel_right
    rw [hk.comp_zero, HasZeroMorphisms.comp_zero]
  have hIdComp : 𝟙 Y ≫ HasCokernels.cHom f = HasZeroMorphisms.zeroMap Y (HasCokernels.coker f) := by
    rw [hZero, HasZeroMorphisms.comp_zero]
  let invArrow := hk.lift (𝟙 Y) hIdComp
  have hInvLeft : invArrow ≫ f = 𝟙 Y := hk.lift_comm (𝟙 Y) hIdComp
  have hInvRight : f ≫ invArrow = 𝟙 X := by
    apply hm.cancel_left
    rw [IsAssociative.assoc, hInvLeft, IsLeftUnital.id_comp, IsRightUnital.comp_id]
  exact ⟨⟨f, invArrow, hInvRight, hInvLeft⟩, rfl⟩

/-- Propositional corollary: a monic and epic arrow yields a `Nonempty (Iso C X Y)`. -/
theorem iso_of_mono_epi [IsAbelian C] {X Y : C} (f : X ⟶ Y) [IsMono f] [IsEpi f] :
    Nonempty (Iso C X Y) :=
  ⟨(isoOfMonoEpi f).val⟩

end Abelian

end Exact
