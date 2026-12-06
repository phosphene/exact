import Exact.Category.Core
import Exact.Homological.Zero

universe v u

/-!
# Exact.Kernel (Kernels, Cokernels, Normal Monics and Normal Epics)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter VIII.1 ("Kernels and Cokernels", pp. 190–194).

David A. Buchsbaum (1955), "Exact categories and duality".
Alexander Grothendieck (1957), "Sur quelques points d'algèbre homologique" (Tôhoku).
-/

namespace Exact

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- The universal property of a Kernel morphism `k : K ⟶ X` of `f : X ⟶ Y`. -/
structure IsKernel {K X Y : C} (k : K ⟶ X) (f : X ⟶ Y) where
  comp_zero : k ≫ f = HasZeroMorphisms.zeroMap K Y
  lift {W : C} (h : W ⟶ X) (hComm : h ≫ f = HasZeroMorphisms.zeroMap W Y) : W ⟶ K
  lift_comm {W : C} (h : W ⟶ X) (hComm : h ≫ f = HasZeroMorphisms.zeroMap W Y) :
    lift h hComm ≫ k = h
  uniq {W : C} (h : W ⟶ X) (hComm : h ≫ f = HasZeroMorphisms.zeroMap W Y) (l : W ⟶ K) :
    l ≫ k = h → l = lift h hComm

/-- The universal property of a Cokernel morphism `p : Y ⟶ Q` of `f : X ⟶ Y`. -/
structure IsCokernel {X Y Q : C} (f : X ⟶ Y) (p : Y ⟶ Q) where
  zero_comp : f ≫ p = HasZeroMorphisms.zeroMap X Q
  desc {Z : C} (h : Y ⟶ Z) (hComm : f ≫ h = HasZeroMorphisms.zeroMap X Z) : Q ⟶ Z
  desc_comm {Z : C} (h : Y ⟶ Z) (hComm : f ≫ h = HasZeroMorphisms.zeroMap X Z) :
    p ≫ desc h hComm = h
  uniq {Z : C} (h : Y ⟶ Z) (hComm : f ≫ h = HasZeroMorphisms.zeroMap X Z) (d : Q ⟶ Z) :
    p ≫ d = h → d = desc h hComm

/-- Every kernel is a monomorphism (Mac Lane VIII.1). -/
theorem kernel_is_mono {K X Y : C} (k : K ⟶ X) (f : X ⟶ Y) (hk : IsKernel k f) :
    IsMono k where
  cancel_left {Z} g h hEq := by
    have hgComp : (g ≫ k) ≫ f = HasZeroMorphisms.zeroMap Z Y := by
      rw [IsAssociative.assoc, hk.comp_zero, HasZeroMorphisms.comp_zero]
    have hhComp : (h ≫ k) ≫ f = HasZeroMorphisms.zeroMap Z Y := by
      rw [IsAssociative.assoc, hk.comp_zero, HasZeroMorphisms.comp_zero]
    have hgLift := hk.uniq (g ≫ k) hgComp g rfl
    have hhLift := hk.uniq (h ≫ k) hhComp h rfl
    rw [hgLift, hhLift]
    congr 1

/-- Every cokernel is an epimorphism (Mac Lane VIII.1). -/
theorem cokernel_is_epi {X Y Q : C} (f : X ⟶ Y) (p : Y ⟶ Q) (hp : IsCokernel f p) :
    IsEpi p where
  cancel_right {Z} g h hEq := by
    have hgComp : f ≫ (p ≫ g) = HasZeroMorphisms.zeroMap X Z := by
      rw [← IsAssociative.assoc, hp.zero_comp, HasZeroMorphisms.zero_comp]
    have hhComp : f ≫ (p ≫ h) = HasZeroMorphisms.zeroMap X Z := by
      rw [← IsAssociative.assoc, hp.zero_comp, HasZeroMorphisms.zero_comp]
    have hgDesc := hp.uniq (p ≫ g) hgComp g rfl
    have hhDesc := hp.uniq (p ≫ h) hhComp h rfl
    rw [hgDesc, hhDesc]
    congr 1

/-- A monic is normal if it is the kernel of some arrow. -/
class IsNormalMono {X Y : C} (m : X ⟶ Y) : Prop extends IsMono m where
  is_kernel_of : ∃ (Z : C) (f : Y ⟶ Z), Nonempty (IsKernel m f)

/-- An epic is normal if it is the cokernel of some arrow. -/
class IsNormalEpi {X Y : C} (p : X ⟶ Y) : Prop extends IsEpi p where
  is_cokernel_of : ∃ (W : C) (f : W ⟶ X), Nonempty (IsCokernel f p)

end Exact
