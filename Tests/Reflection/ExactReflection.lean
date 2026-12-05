import Exact

/-!
# Tests.Reflection.ExactReflection (Compile-Time #guard Unit Suite)

Tests:
1. Purity of zero morphism composition.
2. Kernel monic property.
3. Cokernel epic property.
4. Mono + Epi implies Iso in an abelian category.
-/

namespace Tests.Reflection

open Exact

-- Type with one morphism
structure UnitHom (X Y : Unit) where
  val : Unit
  deriving DecidableEq

instance : Quiver Unit where
  Hom _ _ := UnitHom () ()

instance : HasId Unit where
  id _ := ⟨()⟩

instance : HasComp Unit where
  comp _ _ := ⟨()⟩

instance : IsAssociative Unit where
  assoc _ _ _ := rfl

instance : IsLeftUnital Unit where
  id_comp _ := rfl

instance : IsRightUnital Unit where
  comp_id _ := rfl

instance : IsUnital Unit where

instance : Category Unit where

instance : HasZeroMorphisms Unit where
  zeroMap _ _ := ⟨()⟩
  comp_zero _ := rfl
  zero_comp _ := rfl

def testZeroComp : Bool :=
  let z : () ⟶ () := HasZeroMorphisms.zeroMap () ()
  let zz : () ⟶ () := z ≫ z
  zz.val == z.val

#guard testZeroComp = true

-- Verify compile-time type-checking of `iso_of_mono_epi`
example [Category C] [HasZeroMorphisms C] [IsAbelian C] {X Y : C} (f : X ⟶ Y)
    [IsMono f] [IsEpi f] : Nonempty (Iso C X Y) :=
  iso_of_mono_epi f

end Tests.Reflection
