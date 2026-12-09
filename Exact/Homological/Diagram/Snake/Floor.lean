import Exact.Category.Core
import Exact.Category.Morphism
import Exact.Homological.Zero
import Exact.Homological.Kernel
import Exact.Homological.Limit.Pushout

universe v u

/-!
# Exact.Homological.Diagram.Snake.Floor (Cokernel Property of Snake Pushout Floor)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter VIII.4 ("Diagram Lemmas", pp. 206–208).
-/

namespace Exact

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- Dual: pushout of a cokernel-sending map preserves the cokernel out of the pushout object. -/
def pushoutCokernelOfCokernel {A' B' C'_obj a₁ d' : C}
    (m' : A' ⟶ B') (e' : B' ⟶ C'_obj) (he' : IsCokernel m' e')
    (p : A' ⟶ a₁) (p' : B' ⟶ d') (u' : a₁ ⟶ d')
    (po : IsPushout m' p p' u') :
    let hComm : m' ≫ e' = p ≫ HasZeroMorphisms.zeroMap a₁ C'_obj := by
      rw [he'.zero_comp, HasZeroMorphisms.comp_zero]
    IsCokernel u' (po.desc e' (HasZeroMorphisms.zeroMap a₁ C'_obj) hComm) := by
  intro hComm
  let s' := po.desc e' (HasZeroMorphisms.zeroMap a₁ C'_obj) hComm
  have hp'S' : p' ≫ s' = e' := po.desc_fst e' (HasZeroMorphisms.zeroMap a₁ C'_obj) hComm
  have hu'S' : u' ≫ s' = HasZeroMorphisms.zeroMap a₁ C'_obj :=
    po.desc_snd e' (HasZeroMorphisms.zeroMap a₁ C'_obj) hComm
  exact {
    zero_comp := hu'S'
    desc := fun {Z} w hw =>
      have hm'w : m' ≫ (p' ≫ w) = HasZeroMorphisms.zeroMap A' Z := by
        rw [← IsAssociative.assoc, po.comm, IsAssociative.assoc, hw, HasZeroMorphisms.comp_zero]
      he'.desc (p' ≫ w) hm'w
    desc_comm := fun {Z} w hw => by
      have hm'w : m' ≫ (p' ≫ w) = HasZeroMorphisms.zeroMap A' Z := by
        rw [← IsAssociative.assoc, po.comm, IsAssociative.assoc, hw, HasZeroMorphisms.comp_zero]
      let d := he'.desc (p' ≫ w) hm'w
      have hP' : p' ≫ (s' ≫ d) = p' ≫ w := by
        rw [← IsAssociative.assoc, hp'S', he'.desc_comm]
      have hU' : u' ≫ (s' ≫ d) = u' ≫ w := by
        rw [← IsAssociative.assoc, hu'S', HasZeroMorphisms.zero_comp, hw]
      have hSq : m' ≫ (p' ≫ w) = p ≫ (u' ≫ w) := by
        rw [← IsAssociative.assoc, po.comm, IsAssociative.assoc]
      exact (po.uniq (p' ≫ w) (u' ≫ w) hSq (s' ≫ d) hP' hU').trans
        (po.uniq (p' ≫ w) (u' ≫ w) hSq w rfl rfl).symm
    uniq := fun {Z} w hw d hd => by
      have hm'w : m' ≫ (p' ≫ w) = HasZeroMorphisms.zeroMap A' Z := by
        rw [← IsAssociative.assoc, po.comm, IsAssociative.assoc, hw, HasZeroMorphisms.comp_zero]
      apply he'.uniq (p' ≫ w) hm'w d
      rw [← hp'S', IsAssociative.assoc, hd]
  }

end Exact
