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
2. It has a zero object (`HasZeroObject C`) and binary biproducts (`HasBinaryBiproducts C`).
3. Every arrow has a kernel and a cokernel (`HasKernels C`, `HasCokernels C`).
4. Every monomorphism is the kernel of its cokernel (`normal_monos`).
5. Every epimorphism is the cokernel of its kernel (`normal_epis`).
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

/-- Axiom AB1 & AB2: An abelian category (Buchsbaum–Grothendieck–Mac Lane),
    formulated constructively via canonical kernel/cokernel normality witnesses. -/
class IsAbelian (C : Type u) [Category.{v} C] [Preadditive C] extends
  HasZeroObject C, HasBinaryBiproducts C, HasKernels C, HasCokernels C where
  normal_monos : ∀ {X Y : C} (m : X ⟶ Y) [IsMono m], IsKernel m (HasCokernels.cHom m)
  normal_epis : ∀ {X Y : C} (p : X ⟶ Y) [IsEpi p], IsCokernel (HasKernels.kHom p) p

/-- In an abelian category, every monomorphism is propositionally normal. -/
theorem isNormalMono_of_abelian [Preadditive C] [IsAbelian C]
    {X Y : C} (m : X ⟶ Y) [IsMono m] : IsNormalMono m where
  is_kernel_of := ⟨HasCokernels.coker m, HasCokernels.cHom m, ⟨IsAbelian.normal_monos m⟩⟩

/-- In an abelian category, every epimorphism is propositionally normal. -/
theorem isNormalEpi_of_abelian [Preadditive C] [IsAbelian C]
    {X Y : C} (p : X ⟶ Y) [IsEpi p] : IsNormalEpi p where
  is_cokernel_of := ⟨HasKernels.ker p, HasKernels.kHom p, ⟨IsAbelian.normal_epis p⟩⟩

end Exact
