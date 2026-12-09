import Exact.Category.Core
import Exact.Category.Morphism
import Exact.Homological.Zero
import Exact.Homological.Kernel
import Exact.Homological.Limit.Pullback

universe v u

/-!
# Exact.Homological.Diagram.Snake.Roof (Kernel Property of Snake Pullback Roof)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter VIII.4 ("Diagram Lemmas", pp. 206–208).
-/

namespace Exact

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- Pullback of a kernel-receiving map preserves the kernel into the pullback object. -/
def pullbackKernelOfKernel {A B C_obj c₀ d : C}
    (m : A ⟶ B) (e : B ⟶ C_obj) (hm : IsKernel m e)
    (k : c₀ ⟶ C_obj) (k' : d ⟶ B) (u : d ⟶ c₀)
    (pb : IsPullback k' u e k) :
    let hComm : m ≫ e = HasZeroMorphisms.zeroMap A c₀ ≫ k := by
      rw [hm.comp_zero, HasZeroMorphisms.zero_comp]
    IsKernel (pb.lift m (HasZeroMorphisms.zeroMap A c₀) hComm) u := by
  intro hComm
  let s := pb.lift m (HasZeroMorphisms.zeroMap A c₀) hComm
  have hsK' : s ≫ k' = m := pb.lift_fst m (HasZeroMorphisms.zeroMap A c₀) hComm
  have hsU : s ≫ u = HasZeroMorphisms.zeroMap A c₀ :=
    pb.lift_snd m (HasZeroMorphisms.zeroMap A c₀) hComm
  exact {
    comp_zero := hsU
    lift := fun {W} w hw =>
      have hwe : (w ≫ k') ≫ e = HasZeroMorphisms.zeroMap W C_obj := by
        rw [IsAssociative.assoc, pb.comm, ← IsAssociative.assoc, hw, HasZeroMorphisms.zero_comp]
      hm.lift (w ≫ k') hwe
    lift_comm := fun {W} w hw => by
      have hwe : (w ≫ k') ≫ e = HasZeroMorphisms.zeroMap W C_obj := by
        rw [IsAssociative.assoc, pb.comm, ← IsAssociative.assoc, hw, HasZeroMorphisms.zero_comp]
      let l := hm.lift (w ≫ k') hwe
      have hlK' : (l ≫ s) ≫ k' = w ≫ k' := by
        rw [IsAssociative.assoc, hsK', hm.lift_comm]
      have hlU : (l ≫ s) ≫ u = w ≫ u := by
        rw [IsAssociative.assoc, hsU, HasZeroMorphisms.comp_zero, hw]
      have hSq : (w ≫ k') ≫ e = (w ≫ u) ≫ k := by
        rw [IsAssociative.assoc, pb.comm, ← IsAssociative.assoc]
      exact (pb.uniq (w ≫ k') (w ≫ u) hSq (l ≫ s) hlK' hlU).trans
        (pb.uniq (w ≫ k') (w ≫ u) hSq w rfl rfl).symm
    uniq := fun {W} w hw l hl => by
      have hwe : (w ≫ k') ≫ e = HasZeroMorphisms.zeroMap W C_obj := by
        rw [IsAssociative.assoc, pb.comm, ← IsAssociative.assoc, hw, HasZeroMorphisms.zero_comp]
      apply hm.uniq (w ≫ k') hwe l
      rw [← hsK', ← IsAssociative.assoc, hl]
  }

end Exact
