import Exact.Category.Core
import Exact.Homological.Zero
import Exact.Homological.Kernel
import Exact.Homological.Preadditive
import Exact.Homological.Abelian

universe v u

/-!
# Exact.Homological.Complex.Slice (3-Term Chain Complex Slice Data)

## Conceptual Genealogy
Saunders Mac Lane (1963), *Homology*, Chapter II.1 ("Complexes", pp. 35–38);
Saunders Mac Lane (1971), *Categories for the Working Mathematician*, Chapter VIII.3–4.

## Content
A 3-term complex slice $A \xrightarrow{d_1} B \xrightarrow{d_2} C$ with $d_1 \gg d_2 = 0$,
its boundary factorization $d_1 = e_1 \gg m_1$, and cycles $Z = \ker d_2$.
-/

namespace Exact

open Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A 3-term complex slice `A ─d₁─⟶ B ─d₂─⟶ C_obj` satisfying `d₁ ≫ d₂ = 0`. -/
structure ComplexSlice (C : Type u) [Category.{v} C] [Preadditive C] where
  A : C
  B : C
  C_obj : C
  d1 : A ⟶ B
  d2 : B ⟶ C_obj
  d_comp_zero : d1 ≫ d2 = HasZeroMorphisms.zeroMap A C_obj

namespace ComplexSlice

variable [IsAbelian C] (S : ComplexSlice C)

/-- Canonical epi-monic factorization of the incoming differential `d₁ = e₁ ≫ m₁`. -/
abbrev imFact : Abelian.EpiMonicFactorization S.d1 :=
  Abelian.epiMonicFactorization S.d1

/-- Boundary subobject: image of `d₁`. -/
abbrev boundaries : C :=
  (imFact S).imObj

/-- Monic inclusion of boundaries into `B`: `im(d₁) ↪ B`. -/
abbrev boundaryInc : S.boundaries ⟶ S.B :=
  (imFact S).m

instance : IsMono S.boundaryInc :=
  (imFact S).hmMono

/-- Cycle subobject: kernel of `d₂`. -/
abbrev cycles : C :=
  HasKernels.ker S.d2

/-- Monic inclusion of cycles into `B`: `ker(d₂) ↪ B`. -/
abbrev cycleInc : S.cycles ⟶ S.B :=
  HasKernels.kHom S.d2

instance : IsMono S.cycleInc :=
  kernel_is_mono S.cycleInc S.d2 (HasKernels.is_kernel S.d2)

/-- Proof that `boundaryInc ≫ d₂ = 0`. -/
theorem boundary_comp_d2_zero :
    S.boundaryInc ≫ S.d2 = HasZeroMorphisms.zeroMap S.boundaries S.C_obj := by
  let fact := imFact S
  have heEpi := fact.heEpi
  show fact.m ≫ S.d2 = HasZeroMorphisms.zeroMap fact.imObj S.C_obj
  apply heEpi.cancel_right
  calc
    fact.e ≫ (fact.m ≫ S.d2) = (fact.e ≫ fact.m) ≫ S.d2 := by rw [← IsAssociative.assoc]
    _ = S.d1 ≫ S.d2 := by rw [fact.fac]
    _ = HasZeroMorphisms.zeroMap S.A S.C_obj := S.d_comp_zero
    _ = fact.e ≫ HasZeroMorphisms.zeroMap fact.imObj S.C_obj := by rw [HasZeroMorphisms.comp_zero]

end ComplexSlice

end Exact
