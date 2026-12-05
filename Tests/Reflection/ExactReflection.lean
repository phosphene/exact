import Exact

/-!
# Tests.Reflection.ExactReflection (Compile-Time #guard Unit Suite)

Tests:
1. Purity of zero morphism composition.
2. Kernel monic property.
3. Cokernel epic property.
4. Mono + Epi implies Iso in an abelian category.
5. Preadditive hom-group operations and equalizer/kernel bi-directional translation.
6. Mac Lane Theorem 2: Biproduct orthogonality and product/coproduct universality.
7. Mac Lane I.5 & VIII.1: Null object uniqueness and independence of zero arrow.
8. Mac Lane I.5: Split monics are monic, split epis are epic, idempotent splitting.
9. Mac Lane VIII.1: Kernel-Cokernel Galois connection and Lemma 1 canonical factorization.
10. Mac Lane VIII.3: Abelian category epi-monic factorization, mediator, and First Isomorphism Theorem.
-/

namespace Tests.Reflection

open Exact
open Exact.Preadditive
open Exact.Galois
open Exact.Abelian

-- Trivial preadditive category on Unit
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

instance : Preadditive Unit where
  homAdd := ⟨fun _ _ => ⟨()⟩⟩
  homZero := ⟨⟨()⟩⟩
  homNeg := ⟨fun _ => ⟨()⟩⟩
  homSub := ⟨fun _ _ => ⟨()⟩⟩
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_zero _ := rfl
  add_left_neg _ := rfl
  add_comm _ _ := rfl
  sub_eq_add_neg _ _ := rfl
  comp_add _ _ _ := rfl
  add_comp _ _ _ := rfl

def testZeroComp : Bool :=
  let z : () ⟶ () := HasZeroMorphisms.zeroMap () ()
  let zz : () ⟶ () := z ≫ z
  zz.val == z.val

#guard testZeroComp = true

-- Verify compile-time type-checking of `iso_of_mono_epi`
example [Category C] [Preadditive C] [IsAbelian C] {X Y : C} (f : X ⟶ Y)
    [IsMono f] [IsEpi f] : Nonempty (Iso C X Y) :=
  iso_of_mono_epi f

-- Verify compile-time type-checking of Mac Lane VIII.1 equalizer ↔ kernel of difference
example [Category C] [Preadditive C] {E X Y : C} (e : E ⟶ X) (f g : X ⟶ Y)
    (hk : IsKernel e (f - g)) : IsEqualizer e f g :=
  equalizerOfKernelSub e f g hk

example [Category C] [Preadditive C] {E X Y : C} (e : E ⟶ X) (f g : X ⟶ Y)
    (he : IsEqualizer e f g) : IsKernel e (f - g) :=
  kernelSubOfEqualizer e f g he

-- Verify compile-time type-checking of Mac Lane VIII.2 Biproduct Theorem
example [Category C] [Preadditive C] {A B : C} (bip : Biproduct A B) :
    bip.i₁ ≫ bip.p₂ = 0 :=
  bip.i₁_p₂

example [Category C] [Preadditive C] {A B : C} (bip : Biproduct A B) :
    IsProduct A B bip.pt bip.p₁ bip.p₂ :=
  bip.isProduct

example [Category C] [Preadditive C] {A B : C} (bip : Biproduct A B) :
    IsCoproduct A B bip.pt bip.i₁ bip.i₂ :=
  bip.isCoproduct

-- Verify compile-time reflection for Mac Lane I.5 & VIII.1: Independence of Zero Arrow
example [Category C] (Z₁ Z₂ : C) [IsZeroObject Z₁] [IsZeroObject Z₂] (A B : C) :
    zeroArrowThrough Z₁ A B = zeroArrowThrough Z₂ A B :=
  zero_arrow_independent Z₁ Z₂ A B

noncomputable example [Category C] (Z₁ Z₂ : C) [IsZeroObject Z₁] [IsZeroObject Z₂] :
    Iso C Z₁ Z₂ :=
  zeroObjectIso Z₁ Z₂

-- Verify compile-time reflection for Mac Lane I.5: Split monics and idempotents
example [Category C] {A B : C} (f : A ⟶ B) [IsSplitMono f] : IsMono f :=
  inferInstance

example [Category C] {A B : C} (f : A ⟶ B) [IsSplitEpi f] : IsEpi f :=
  inferInstance

example [Category C] {A : C} (e : A ⟶ A) (s : SplitsIdempotent e) : IsIdempotent e :=
  idempotent_of_splits e s

-- Verify compile-time reflection for Mac Lane VIII.1: Galois connection & Lemma 1
example [Category C] [HasZeroMorphisms C] {A X Y : C} (f : A ⟶ X) (u : X ⟶ Y)
    {K : C} (k : K ⟶ X) (hk : IsKernel k u)
    {Q : C} (p : X ⟶ Q) (hp : IsCokernel f p) :
    (InboundFactor f k ↔ OutboundFactor p u) :=
  galois_connection f u k hk p hp

example [Category C] [HasZeroMorphisms C] {X Y : C} (f : X ⟶ Y)
    (cf : CanonicalFactorization f)
    (all_monos_kernels : ∀ {A B : C} (m : A ⟶ B) [IsMono m],
      ∃ (W : C) (p : B ⟶ W), Nonempty (IsKernel m p))
    (equalizers_exist : ∀ {A B : C} (r s : A ⟶ B),
      ∃ (E : C) (e : E ⟶ A), Nonempty (IsEqualizer e r s)) :
    IsEpi cf.q :=
  q_is_epi_of_normal_monos f cf all_monos_kernels equalizers_exist

-- Verify compile-time reflection for Mac Lane VIII.3: Epi-Monic Factorization & First Isomorphism Theorem
noncomputable example [Category C] [Preadditive C] [IsAbelian C] {X Y : C} (f : X ⟶ Y) :
    EpiMonicFactorization f :=
  epiMonicFactorization f

noncomputable example [Category C] [Preadditive C] [IsAbelian C] {X Y : C} (f : X ⟶ Y)
    (fact₁ fact₂ : EpiMonicFactorization f) : Iso C fact₁.imObj fact₂.imObj :=
  coimage_iso_image f fact₁ fact₂

end Tests.Reflection
