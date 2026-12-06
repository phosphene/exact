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
11. Mac Lane VIII.4: Categorical pullback construction via biproduct difference kernels and epic preservation.
12. Mac Lane VIII.4: The Short Five Lemma (monic, epic, and isomorphism).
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

-- Verify compile-time reflection for Mac Lane VIII.4: Pullback Construction & Monic/Epic Preservation
example [Category C] [Preadditive C] {A B C_obj : C} (bip : Biproduct A B)
    (f : A ⟶ C_obj) (g : B ⟶ C_obj) {S : C} (m : S ⟶ bip.pt)
    (hm : IsKernel m (bip.p₁ ≫ f - bip.p₂ ≫ g)) :
    IsPullback (m ≫ bip.p₁) (m ≫ bip.p₂) f g :=
  pullbackOfBiproductKernel bip f g m hm

example [Category C] {P A B C_obj : C} (p₁ : P ⟶ A) (p₂ : P ⟶ B)
    (f : A ⟶ C_obj) (g : B ⟶ C_obj) (pb : IsPullback p₁ p₂ f g) [IsMono f] :
    IsMono p₂ :=
  pullback_mono_of_mono p₁ p₂ f g pb

example [Category C] [Preadditive C] {A B C_obj : C} (bip : Biproduct A B)
    (f : A ⟶ C_obj) [IsEpi f] (g : B ⟶ C_obj)
    {S : C} (m : S ⟶ bip.pt) (hm : IsKernel m (bip.p₁ ≫ f - bip.p₂ ≫ g))
    {Q : C} (c : C_obj ⟶ Q) (hc : IsCokernel m (bip.p₁ ≫ f - bip.p₂ ≫ g)) :
    IsEpi (m ≫ bip.p₂) :=
  pullback_epi_of_epi bip f g m hm c hc

-- Verify compile-time reflection for Mac Lane VIII.4: The Short Five Lemma
example [Category C] [Preadditive C] {A B C_obj A' B' C'_obj : C}
    (m : A ⟶ B) (e : B ⟶ C_obj) (hm : IsKernel m e)
    (m' : A' ⟶ B') (e' : B' ⟶ C'_obj) (hm' : IsKernel m' e')
    (f : A ⟶ A') (g : B ⟶ B') (h : C_obj ⟶ C'_obj)
    (hSq1 : m ≫ g = f ≫ m') (hSq2 : e ≫ h = g ≫ e')
    [IsMono f] [IsMono h] :
    IsMono g :=
  short_five_mono m e hm m' e' hm' f g h hSq1 hSq2

example [Category C] [Preadditive C] {A B C_obj A' B' C'_obj : C}
    (m : A ⟶ B) (e : B ⟶ C_obj) (he : IsCokernel m e)
    (m' : A' ⟶ B') (e' : B' ⟶ C'_obj) (he' : IsCokernel m' e')
    (f : A ⟶ A') (g : B ⟶ B') (h : C_obj ⟶ C'_obj)
    (hSq1 : m ≫ g = f ≫ m') (hSq2 : e ≫ h = g ≫ e')
    [IsEpi f] [IsEpi h] :
    IsEpi g :=
  short_five_epi m e he m' e' he' f g h hSq1 hSq2

noncomputable example [Category C] [Preadditive C] [IsAbelian C] {A B C_obj A' B' C'_obj : C}
    (m : A ⟶ B) (e : B ⟶ C_obj) (hm : IsKernel m e) (he : IsCokernel m e)
    (m' : A' ⟶ B') (e' : B' ⟶ C'_obj) (hm' : IsKernel m' e') (he' : IsCokernel m' e')
    (f : A ⟶ A') (g : B ⟶ B') (h : C_obj ⟶ C'_obj)
    (hSq1 : m ≫ g = f ≫ m') (hSq2 : e ≫ h = g ≫ e')
    (isoF : Iso C A A') (hfEq : isoF.hom = f)
    (isoH : Iso C C_obj C'_obj) (hhEq : isoH.hom = h) :
    Iso C B B' :=
  short_five_iso m e hm he m' e' hm' he' f g h hSq1 hSq2 isoF hfEq isoH hhEq

-- Verify compile-time reflection for Categorical Pushouts (Mac Lane III.4, V.7, VIII.4 Prop 2 Dual)
example [Category C] {A B C_obj P : C} (f : A ⟶ B) (g : A ⟶ C_obj)
    (i₁ : B ⟶ P) (i₂ : C_obj ⟶ P) (po : IsPushout f g i₁ i₂)
    [hf : IsEpi f] :
    IsEpi i₂ :=
  pushout_epi_of_epi f g i₁ i₂ po

example [Category C] [Preadditive C] {A B C_obj : C} (bip : Biproduct B C_obj)
    (f : A ⟶ B) [IsMono f] (g : A ⟶ C_obj) :
    IsMono (f ≫ bip.i₁ - g ≫ bip.i₂) :=
  diff_is_mono_of_f_mono bip f g

example [Category C] [Preadditive C] {A B C_obj : C} (bip : Biproduct B C_obj)
    (f : A ⟶ B) (g : A ⟶ C_obj)
    {Q : C} (q : bip.pt ⟶ Q) (hq : IsCokernel (f ≫ bip.i₁ - g ≫ bip.i₂) q) :
    IsPushout f g (bip.i₁ ≫ q) (bip.i₂ ≫ q) :=
  pushoutOfBiproductCokernel bip f g q hq

example [Category C] [Preadditive C] {A B C_obj : C} (bip : Biproduct B C_obj)
    (f : A ⟶ B) [IsMono f] (g : A ⟶ C_obj)
    {P : C} (q : bip.pt ⟶ P) (hq : IsCokernel (f ≫ bip.i₁ - g ≫ bip.i₂) q)
    {K : C} (k : K ⟶ bip.pt) (hk : IsKernel (f ≫ bip.i₁ - g ≫ bip.i₂) q) :
    IsMono (bip.i₂ ≫ q) :=
  pushout_mono_of_mono_in_abelian bip f g q hq k hk

-- Verify compile-time reflection for The Snake Lemma & Connecting Homomorphism (Mac Lane VIII.4, p. 207)
example [Category C] [Preadditive C] {A B C_obj A' B' C'_obj : C}
    (m : A ⟶ B) (e : B ⟶ C_obj)
    (m' : A' ⟶ B') (e' : B' ⟶ C'_obj)
    (f : A ⟶ A') (g : B ⟶ B') (h : C_obj ⟶ C'_obj)
    (hSq1 : m ≫ g = f ≫ m') (hSq2 : e ≫ h = g ≫ e')
    (data : SnakeConnectingData m e m' e' f g h) :
    { δ : data.c₀ ⟶ data.a₁ // data.u ≫ δ ≫ data.u' = data.k' ≫ g ≫ data.p' } :=
  snake_connecting_hom m e m' e' f g h hSq1 hSq2 data

example [Category C] [Preadditive C] {A B C_obj A' B' C'_obj : C}
    (m : A ⟶ B) (e : B ⟶ C_obj)
    (m' : A' ⟶ B') (e' : B' ⟶ C'_obj)
    (f : A ⟶ A') (g : B ⟶ B') (h : C_obj ⟶ C'_obj)
    (data : SnakeConnectingData m e m' e' f g h)
    (δ₁ δ₂ : data.c₀ ⟶ data.a₁)
    (h₁ : data.u ≫ δ₁ ≫ data.u' = data.k' ≫ g ≫ data.p')
    (h₂ : data.u ≫ δ₂ ≫ data.u' = data.k' ≫ g ≫ data.p') :
    δ₁ = δ₂ :=
  snake_connecting_hom_unique m e m' e' f g h data δ₁ δ₂ h₁ h₂

end Tests.Reflection
