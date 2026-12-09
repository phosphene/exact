import Exact.Category.Core
import Exact.Homological.Zero
import Exact.Homological.Kernel
import Exact.Homological.Preadditive
import Exact.Homological.Biproduct

universe v u

/-!
# Exact.Homological.Abelian.Core (The Buchsbaum–Grothendieck–Mac Lane Axioms)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter VIII.3 ("Abelian Categories", pp. 198–202).
David A. Buchsbaum (1955), "Exact categories and duality".
Alexander Grothendieck (1957), "Sur quelques points d'algèbre homologique" (Tôhoku Math. J.).

## Content
A category `C` is **abelian** (`IsAbelian C`) when:
1. It is preadditive (`Preadditive C`).
2. It has binary biproducts (`HasBinaryBiproducts C`).
3. Every arrow has a kernel and a cokernel (`HasKernels C`, `HasCokernels C`).
4. Every monomorphism is normal (`IsNormalMono m`).
5. Every epimorphism is normal (`IsNormalEpi p`).
-/

namespace Exact

variable {C : Type u} [Category.{v} C]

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

end Exact
