import Exact.Category
import Exact.Zero
import Exact.Kernel
import Exact.Preadditive
import Exact.Biproduct

universe v u

/-!
# Exact.Abelian (Abelian Categories: The Buchsbaum–Grothendieck–Mac Lane Axioms)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter VIII.3 ("Abelian Categories", pp. 198–201).

David A. Buchsbaum (1955), "Exact categories and duality".
Alexander Grothendieck (1957), "Sur quelques points d'algèbre homologique" (Tôhoku Math. J.).
-/

namespace Exact

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A category has all kernels if every arrow has a kernel. -/
class HasKernels (C : Type u) [Category.{v} C] [HasZeroMorphisms C] where
  ker {X Y : C} (f : X ⟶ Y) : C
  kHom {X Y : C} (f : X ⟶ Y) : ker f ⟶ X
  is_kernel {X Y : C} (f : X ⟶ Y) : IsKernel (kHom f) f

/-- A category has all cokernels if every arrow has a cokernel. -/
class HasCokernels (C : Type u) [Category.{v} C] [HasZeroMorphisms C] where
  coker {X Y : C} (f : X ⟶ Y) : C
  cHom {X Y : C} (f : X ⟶ Y) : Y ⟶ coker f
  is_cokernel {X Y : C} (f : X ⟶ Y) : IsCokernel f (cHom f)

/-- Axiom AB1 & AB2: An abelian category in the sense of Buchsbaum, Grothendieck, and Mac Lane. -/
class IsAbelian (C : Type u) [Category.{v} C] [Preadditive C] extends
  HasBinaryBiproducts C, HasKernels C, HasCokernels C where
  normal_monos : ∀ {X Y : C} (m : X ⟶ Y) [IsMono m], IsNormalMono m
  normal_epis : ∀ {X Y : C} (p : X ⟶ Y) [IsEpi p], IsNormalEpi p

/-- Fundamental Theorem (Mac Lane VIII.3, p. 199):
    In an abelian category, any arrow that is both monic and epi is an isomorphism. -/
theorem iso_of_mono_epi [IsAbelian C] {X Y : C} (f : X ⟶ Y) [hm : IsMono f] [he : IsEpi f] :
    Nonempty (Iso C X Y) := by
  have normMono := IsAbelian.normal_monos f
  rcases normMono.is_kernel_of with ⟨Z, g, ⟨hk⟩⟩
  have hZero : g = HasZeroMorphisms.zeroMap Y Z := by
    apply he.cancel_right
    rw [hk.comp_zero, HasZeroMorphisms.comp_zero]
  -- Since g = 0, the identity 𝟙 Y is a competitor to the kernel lift
  have hIdComp : 𝟙 Y ≫ g = HasZeroMorphisms.zeroMap Y Z := by
    rw [hZero, HasZeroMorphisms.comp_zero]
  let invArrow := hk.lift (𝟙 Y) hIdComp
  have hInvLeft : invArrow ≫ f = 𝟙 Y := hk.lift_comm (𝟙 Y) hIdComp
  have hInvRight : f ≫ invArrow = 𝟙 X := by
    apply hm.cancel_left
    rw [IsAssociative.assoc, hInvLeft, IsLeftUnital.id_comp, IsRightUnital.comp_id]
  exact ⟨⟨f, invArrow, hInvRight, hInvLeft⟩⟩

end Exact
