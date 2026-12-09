import Exact.Homological.Complex.Slice

universe v u

/-!
# Exact.Homological.Complex.Inclusion (Boundary-to-Cycle Monic Inclusion)

## Conceptual Genealogy
Saunders Mac Lane (1963), *Homology*, Chapter II.1 & II.4 ("Subquotients", pp. 38–42).

## Content
The canonical boundary-to-cycle inclusion morphism `κ : im(d₁) ⟶ ker(d₂)`
and proof that it is a monomorphism.
-/

namespace Exact

open Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C] [IsAbelian C]

namespace ComplexSlice

variable (S : ComplexSlice C)

/-- The canonical boundary-to-cycle inclusion `κ : im(d₁) ⟶ ker(d₂)`. -/
def boundaryToCycle : S.boundaries ⟶ S.cycles :=
  (HasKernels.is_kernel S.d2).lift S.boundaryInc (boundary_comp_d2_zero S)

@[simp] theorem boundaryToCycle_comp_cycleInc :
    S.boundaryToCycle ≫ S.cycleInc = S.boundaryInc :=
  (HasKernels.is_kernel S.d2).lift_comm S.boundaryInc (boundary_comp_d2_zero S)

instance : IsMono S.boundaryToCycle where
  cancel_left g h hComm := by
    apply (imFact S).hmMono.cancel_left
    calc
      g ≫ S.boundaryInc = g ≫ (S.boundaryToCycle ≫ S.cycleInc) := by
        rw [boundaryToCycle_comp_cycleInc]
      _ = (g ≫ S.boundaryToCycle) ≫ S.cycleInc := by rw [← IsAssociative.assoc]
      _ = (h ≫ S.boundaryToCycle) ≫ S.cycleInc := by rw [hComm]
      _ = h ≫ (S.boundaryToCycle ≫ S.cycleInc) := by rw [IsAssociative.assoc]
      _ = h ≫ S.boundaryInc := by rw [boundaryToCycle_comp_cycleInc]

end ComplexSlice

end Exact
