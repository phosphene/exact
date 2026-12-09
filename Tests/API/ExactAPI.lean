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
13. Mac Lane VIII.4: Categorical pushout construction and the Snake Lemma connecting homomorphism.
14. Phosphene Genealogical Unit Tests UT-01 to UT-06 (Kneebone, Birkhoff-Mac Lane, Eilenberg-Mac Lane).
-/

namespace Tests.API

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

-- Verify compile-time type-checking of computable `isoOfMonoEpi` (witness-preserving!)
example [Category C] [Preadditive C] [IsAbelian C] {X Y : C} (f : X ⟶ Y)
    [IsMono f] [IsEpi f] : { iso : Iso C X Y // iso.hom = f } :=
  isoOfMonoEpi f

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

example [Category C] (Z₁ Z₂ : C) [IsZeroObject Z₁] [IsZeroObject Z₂] :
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

-- Verify compile-time reflection for Mac Lane VIII.3: Computable Epi-Monic Factorization & First Iso
example [Category C] [Preadditive C] [IsAbelian C] {X Y : C} (f : X ⟶ Y) :
    EpiMonicFactorization f :=
  epiMonicFactorization f

example [Category C] [Preadditive C] [IsAbelian C] {X Y : C} (f : X ⟶ Y)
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

example [Category C] [Preadditive C] [IsAbelian C] {A B C_obj : C} (bip : Biproduct A B)
    (f : A ⟶ C_obj) [IsEpi f] (g : B ⟶ C_obj) :
    IsEpi (HasKernels.kHom (bip.p₁ ≫ f - bip.p₂ ≫ g) ≫ bip.p₂) :=
  pullback_epi_of_epi bip f g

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

example [Category C] [Preadditive C] [IsAbelian C] {A B C_obj A' B' C'_obj : C}
    (m : A ⟶ B) (e : B ⟶ C_obj) (hm : IsKernel m e) (he : IsCokernel m e)
    (m' : A' ⟶ B') (e' : B' ⟶ C'_obj) (hm' : IsKernel m' e') (he' : IsCokernel m' e')
    (f : A ⟶ A') (g : B ⟶ B') (h : C_obj ⟶ C'_obj)
    (hSq1 : m ≫ g = f ≫ m') (hSq2 : e ≫ h = g ≫ e')
    (isoF : Iso C A A') (hfEq : isoF.hom = f)
    (isoH : Iso C C_obj C'_obj) (hhEq : isoH.hom = h) :
    { iso : Iso C B B' // iso.hom = g } :=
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

example [Category C] [Preadditive C] [IsAbelian C] {A B C_obj : C} (bip : Biproduct B C_obj)
    (f : A ⟶ B) [IsMono f] (g : A ⟶ C_obj) :
    IsMono (bip.i₂ ≫ HasCokernels.cHom (f ≫ bip.i₁ - g ≫ bip.i₂)) :=
  pushout_mono_of_mono_in_abelian bip f g

-- Verify computable assembly of SnakeConnectingData from two short exact sequences in `[IsAbelian C]`
example [Category C] [Preadditive C] [IsAbelian C] {A B C_obj A' B' C'_obj : C}
    (top : ShortExactSequence A B C_obj) (bot : ShortExactSequence A' B' C'_obj)
    (f : A ⟶ A') (g : B ⟶ B') (h : C_obj ⟶ C'_obj) :
    SnakeConnectingData top.f top.g bot.f bot.g f g h :=
  mkSnakeConnectingData top bot f g h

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

-- =========================================================================
-- PHOSPHENE GENEALOGICAL UNIT TEST SUITE (UT-01 to UT-06)
-- Standards: [Kn63] Ch. 7, [BM41], [EM45], [ML63], [BM67], [CWM71]
-- =========================================================================

-- UT-01: Preorder / Lattice dual category synthesis ([BM41] Ch. XI.2-3)
class SimplePreorder (α : Type u) where
  le : α → α → Prop
  refl (x : α) : le x x
  trans {x y z : α} : le x y → le y z → le x z

instance (P : Type u) [P_inst : SimplePreorder P] : Quiver.{0} P where
  Hom x y := PLift (P_inst.le x y)

instance (P : Type u) [P_inst : SimplePreorder P] : HasId.{0} P where
  id x := ⟨P_inst.refl x⟩

instance (P : Type u) [P_inst : SimplePreorder P] : HasComp.{0} P where
  comp f g := ⟨P_inst.trans f.down g.down⟩

instance (P : Type u) [SimplePreorder P] : IsAssociative P where
  assoc _ _ _ := rfl

instance (P : Type u) [SimplePreorder P] : IsLeftUnital P where
  id_comp _ := rfl

instance (P : Type u) [SimplePreorder P] : IsRightUnital P where
  comp_id _ := rfl

instance (P : Type u) [SimplePreorder P] : IsUnital P where

instance (P : Type u) [SimplePreorder P] : Category.{0} P where

-- Verification Goal UT-01: Verify Category (Op P) synthesizes automatically via inferInstance
example (P : Type u) [SimplePreorder P] : Category.{0} (Op P) := inferInstance

-- UT-02: Identity uniqueness without associativity ([BM41] Ch. VI.2, [Kn63] Ch. 7)
-- Verification Goal UT-02: Prove uniqueness of HasId using ONLY left and right unit laws
theorem ut02_id_unique {Obj : Type u} [Quiver.{v} Obj] [HasComp.{v} Obj]
    (id1 id2 : (X : Obj) → (X ⟶ X))
    (hL : ∀ {X Y : Obj} (f : X ⟶ Y), id1 X ≫ f = f)
    (hR : ∀ {X Y : Obj} (f : X ⟶ Y), f ≫ id2 Y = f)
    (X : Obj) : id1 X = id2 X := by
  calc
    id1 X = id1 X ≫ id2 X := (hR (id1 X)).symm
    _ = id2 X := hL (id2 X)

-- UT-03: Two-vertex walking arrow graph (Bool) and Path.append_assoc ([BM41] Ch. VI.12, [BM67] Ch. II.7)
-- Verification Goal UT-03: Path.append_assoc holds strictly by word induction with zero quotients
inductive WalkingEdge : Bool → Bool → Type where
  | arr : WalkingEdge false true

instance : Quiver.{0} Bool where
  Hom := WalkingEdge

example (p : Path false false) (q : Path false true) (r : Path true true) :
    Path.append (Path.append p q) r = Path.append p (Path.append q r) :=
  Path.append_assoc p q r

-- UT-04: Free category universal evaluation ([BM67] Ch. II.7, [CWM71] Ch. II.7)
-- Verification Goal UT-04: Universal extension of any Prefunctor G C to Functor (FreeCat G) C
example {G : Type u} [Quiver.{v} G] {C : Type u1} [Category.{v1} C]
    (F : Prefunctor G C) : Functor (FreeCat G) C :=
  evalFreeFunctor F

-- UT-05: Product and Coproduct Universal Arrows ([BM67] Ch. IV.3 & IX.2, [CWM71] Ch. III.1)
instance : Quiver.{u} (Type u) where
  Hom X Y := X → Y

instance : HasComp.{u} (Type u) where
  comp f g := g ∘ f

instance : Quiver.{u} (Type u × Type u) where
  Hom X Y := (X.1 → Y.1) × (X.2 → Y.2)

instance : HasComp.{u} (Type u × Type u) where
  comp f g := (g.1 ∘ f.1, g.2 ∘ f.2)

def DiagPrefunctor : Prefunctor (Type u) (Type u × Type u) where
  obj X := (X, X)
  map h := (h, h)

-- Verification Goal UT-05a: Coproduct satisfies IsUniversalArrow for diagonal functor
theorem ut05_coprod_universal (A B : Type u) :
    IsUniversalArrow DiagPrefunctor (A, B) (A ⊕ B) (Sum.inl, Sum.inr) where
  exists_unique {d} f := by
    let f_bar : A ⊕ B → d := Sum.elim f.1 f.2
    refine ⟨f_bar, ?_, ?_⟩
    · dsimp [HasComp.comp, DiagPrefunctor]
      apply Prod.ext
      · funext a; rfl
      · funext b; rfl
    · intro g hg
      have h1 : g ∘ Sum.inl = f.1 := congrArg Prod.fst hg
      have h2 : g ∘ Sum.inr = f.2 := congrArg Prod.snd hg
      funext x
      cases x with
      | inl a =>
        show g (Sum.inl a) = f.1 a
        rw [← Function.comp_apply (f := g) (g := Sum.inl), h1]
      | inr b =>
        show g (Sum.inr b) = f.2 b
        rw [← Function.comp_apply (f := g) (g := Sum.inr), h2]

-- Verification Goal UT-05b: Cartesian Product satisfies IsUniversalArrowFrom (co-universal arrow) for diagonal functor
theorem ut05_prod_universal (A B : Type u) :
    IsUniversalArrowFrom DiagPrefunctor (A × B) (A, B) (Prod.fst, Prod.snd) where
  exists_unique {d} g := by
    let g_bar : d → A × B := fun x => (g.1 x, g.2 x)
    refine ⟨g_bar, ?_, ?_⟩
    · dsimp [HasComp.comp, DiagPrefunctor]
      apply Prod.ext
      · funext x; rfl
      · funext x; rfl
    · intro h hh
      have h1 : Prod.fst ∘ h = g.1 := congrArg Prod.fst hh
      have h2 : Prod.snd ∘ h = g.2 := congrArg Prod.snd hh
      funext x
      apply Prod.ext
      · show (Prod.fst ∘ h) x = g.1 x
        rw [h1]
      · show (Prod.snd ∘ h) x = g.2 x
        rw [h2]

-- UT-06: Product-Exponential Currying Adjunction in Type ([ML63] Ch. V, [BM67] Ch. IX.4, [CWM71] Ch. IV.1)
def ProdFunctor (B : Type u) : Prefunctor (Type u) (Type u) where
  obj X := X × B
  map f := fun (x, b) => (f x, b)

def ExpFunctor (B : Type u) : Prefunctor (Type u) (Type u) where
  obj Y := B → Y
  map h := fun f b => h (f b)

-- Verification Goal UT-06: Instantiate Adjunction (ProdFunctor B) (ExpFunctor B) in Type
def ut06_currying (B : Type u) : Adjunction (ProdFunctor B) (ExpFunctor B) where
  homEquivLeft f := fun x b => f (x, b)
  homEquivRight g := fun (x, b) => g x b
  left_inv _ := rfl
  right_inv _ := rfl
  natural_left _ _ := rfl
  natural_right _ _ := rfl

-- Domain A Ground Reflection: Verify Exact.Ground.Order.Base constructs
open Exact.Ground.Order

theorem test_natPositiveAddBase_1 : natPositiveAddBase.mem 1 := by
  show 1 ≠ 0
  omega

theorem test_natPositiveAddBase_not_0 : ¬ natPositiveAddBase.mem 0 := by
  show ¬ (0 ≠ 0)
  omega

theorem test_natDivisibilityBase_2 : natDivisibilityBase.mem 2 := by
  show 2 > 1
  omega

theorem test_natDivisibilityBase_not_1 : ¬ natDivisibilityBase.mem 1 := by
  show ¬ (1 > 1)
  omega

-- Domain A Unit 1 Reflection: Stratum A Pure Relational Laws
def testRelLt : Rel Nat := fun a b => a < b

theorem test_testRelLt_trans : IsTrans testRelLt := by
  intro a b c hab hbc
  dsimp [testRelLt] at hab hbc ⊢
  omega

theorem test_testRelLt_irrefl : IsIrrefl testRelLt := by
  intro a ha
  dsimp [testRelLt] at ha
  omega

theorem test_testRelLt_asymm : IsAsymm testRelLt := by
  intro a b hab hba
  dsimp [testRelLt] at hab hba
  omega

theorem test_testRelLt_trichotomous : IsTrichotomous testRelLt := by
  intro a b
  dsimp [testRelLt]
  rcases Nat.lt_trichotomy a b with (hab | rfl | hba)
  · left
    refine ⟨hab, ?_, ?_⟩
    · intro heq; subst heq; omega
    · intro hba; omega
  · right; left
    refine ⟨?_, rfl, ?_⟩
    · intro h; omega
    · intro h; omega
  · right; right
    refine ⟨?_, ?_, hba⟩
    · intro hab; omega
    · intro heq; subst heq; omega

theorem test_testRelLt_converse_trans : IsTrans (Rel.converse testRelLt) :=
  converse_trans test_testRelLt_trans

theorem test_testRelLt_toWeak_trans : IsTrans (Rel.toWeak testRelLt) :=
  toWeak_trans test_testRelLt_trans

theorem test_testRelLt_toWeak_refl : IsRefl (Rel.toWeak testRelLt) :=
  toWeak_refl testRelLt

theorem test_testRelLt_toWeak_antisymm : IsAntisymm (Rel.toWeak testRelLt) :=
  toWeak_antisymm test_testRelLt_asymm

theorem test_testRelLt_toWeak_total : IsTotal (Rel.toWeak testRelLt) :=
  toWeak_total test_testRelLt_trichotomous

-- Domain A Unit 2 Reflection: Forward Bridge from Base to Relation
theorem test_natPositiveAddBase_toRel_trans :
    IsTrans natPositiveAddBase.toRel :=
  AddOrderBase.toRel_trans Nat.add_assoc natPositiveAddBase

theorem test_natPositiveAddBase_toRel_irrefl :
    IsIrrefl natPositiveAddBase.toRel :=
  natPositiveAddBase_toRel_irrefl

theorem test_natPositiveAddBase_toRel_asymm :
    IsAsymm natPositiveAddBase.toRel :=
  natPositiveAddBase_toRel_asymm

theorem test_natPositiveAddBase_toRel_trichotomous :
    IsTrichotomous natPositiveAddBase.toRel :=
  natPositiveAddBase_toRel_trichotomous

-- Domain A Unit 3 Reflection: Stratum B compatibility theorems typecheck universally
theorem test_stratumB_add_compatible {R : Type} [CommRing R] (P : PositiveCone R) :
    IsAddCompatible P.toRel := P.toRel_add_compatible

theorem test_stratumB_add_cancel_compatible {R : Type} [CommRing R] (P : PositiveCone R) :
    IsAddCancelCompatible P.toRel := P.toRel_add_cancel_compatible

theorem test_stratumB_mul_pos_compatible {R : Type} [CommRing R] (P : PositiveCone R) :
    IsMulPosCompatible P.toRel := P.toRel_mul_pos_compatible

-- Domain A Unit 4 Reflection: Returnability round-trip and zero-divisor exclusion
theorem test_returnability_recovers {R : Type} [CommRing R]
    (Rrel : Rel R) (htrans : IsTrans Rrel) (htrich : IsTrichotomous Rrel)
    (hadd : IsAddCompatible Rrel) (hmul : IsMulPosCompatible Rrel) (a b : R) :
    (relToPositiveCone Rrel htrans htrich hadd hmul).lt a b ↔ Rrel a b :=
  relToPositiveCone_recovers Rrel htrans htrich hadd hmul a b

theorem test_no_zero_divisors {R : Type} [CommRing R] (P : PositiveCone R) (x y : R)
    (h : x * y = 0) : x = 0 ∨ y = 0 :=
  positiveCone_no_zero_divisors P x y h

-- Domain A Unit 4 Reflection: Hilbertian boundary counter-model typechecks
theorem test_swappedLt_stratumA :
    IsTrans swappedLt ∧ IsIrrefl swappedLt ∧ IsAsymm swappedLt ∧ IsTrichotomous swappedLt :=
  ⟨swappedLt_trans, swappedLt_irrefl, swappedLt_asymm, swappedLt_trichotomous⟩

-- Domain A Well-Ordering Reflection: Decomposed § 1.4 Theorems
theorem test_wellOrdered_total_typechecks {α : Type} {le : Rel α} {S : α → Prop}
    (hS : IsWellOrderedSub le S) (x y : α) (hx : S x) (hy : S y) :
    le x y ∨ le y x :=
  isWellOrderedSub_total hS x y hx hy

theorem test_gap_theorem_typechecks {R : Type} [CommRing R] (P : PositiveCone R)
    (h_wo : IsWellOrderedSub (Rel.toWeak P.toRel) P.mem) :
    ¬ ∃ c : R, UnitInterval P c :=
  no_element_between_zero_and_one P h_wo

theorem test_induction_theorem_typechecks {R : Type} [CommRing R] (P : PositiveCone R)
    (h_wo : IsWellOrderedSub (Rel.toWeak P.toRel) P.mem) (S : R → Prop)
    (hS_sub : ∀ x, S x → P.mem x) (h1 : S 1) (h_step : ∀ n, S n → S (n + 1)) :
    ∀ x, P.mem x → S x :=
  induction_of_well_ordered P S h1 h_step h_wo hS_sub

-- Domain A Ordering Reflection: Poset Reflection and Boundaries
@[instance_reducible] def test_poset_reflection_typechecks {α : Type} [Preorder α] :
    Poset (PosetReflection α) :=
  inferInstance

theorem test_intDvd_fails_antisymm : ¬ IsAntisymm (α := Int) intDvd :=
  intDvd_not_antisymm

theorem test_bridge_roundtrips {α : Type} {lt : Rel α} (hirr : IsIrrefl lt) :
    ofWeak (ofStrict lt) = lt :=
  ofWeak_ofStrict_roundtrip hirr

-- Domain A Lattice Reflection: Universal Extrema, Consistency, and Obstructions
theorem test_bowtie_has_no_join : ¬ ∃ j : Bowtie, IsJoin Bowtie.a1 Bowtie.a2 j :=
  Bowtie.bowtie_no_join

theorem test_consistency_principle {L : Type} [OrderLattice L] (a b : L) :
    OrderLattice.inf a b = a ↔ OrderLattice.sup a b = b :=
  inf_eq_iff_sup_eq a b

-- Domain A Galois Reflection: Adjunctions, Closure Operators, and Defect Sentinels
theorem test_image_preimage_is_galois {α β : Type} (φ : α → β) :
    IsGalois (P := α → Prop) (Q := β → Prop) (image φ) (preimage φ) :=
  image_preimage_galois φ

theorem test_galois_roundtrip_is_closure {P Q : Type} [Poset P] [Preorder Q]
    {l : P → Q} {u : Q → P} (h : IsGalois l u) :
    IsClosureOp (u ∘ l) :=
  galois_isClosureOp h

theorem test_bounds_is_antitone_galois {P : Type} [Preorder P] :
    IsAntitoneGalois (P := P → Prop) (Q := P → Prop) upperBounds lowerBounds :=
  bounds_antitone_galois

-- Domain A Return Reflection: Ring Return, Poset Factorization, and Valuation Ideals
theorem test_ordered_ring_to_positive_cone_recovers {R : Type} [OrderedRing R] (a b : R) :
    (orderedRingToPositiveCone R).lt a b ↔ a < b :=
  orderedRingToPositiveCone_lt_iff R a b

theorem test_preorder_lift_monotone {α β : Type} [Preorder α] [Poset β]
    (f : α → β) (hf : IsMonotone f) :
    IsMonotone (liftMonotone f hf) :=
  liftMonotone_isMonotone f hf

theorem test_valIdeal_antitone_threshold {R Γ : Type} [CommRing R] [LinearOrder Γ]
    (v : R → Γ) {γ1 γ2 : Γ} (h : γ1 ≤ γ2) :
    Subset (valIdeal v γ2) (valIdeal v γ1) :=
  valIdeal_antitone_threshold v h

-- Grounded Naturality Reflection: Double Dual Commutation & Footnote 2 Bilinear Obstruction
open Exact.Ground.Algebra.Naturality

theorem test_tau_naturality {R : Type} [CommRing R] {M N : Type} [Module R M] [Module R N]
    (f : LinearMap R M N) (x : M) :
    inducedIteratedConjugate f (tau (R := R) x) = tau (R := R) (f.toFun x) :=
  tau_naturality f x

theorem test_tauLinear_naturality {R : Type} [CommRing R] {M N : Type} [Module R M] [Module R N]
    (f : LinearMap R M N) :
    compLinear (inducedIteratedConjugateLinear f) (tauLinear (R := R)) =
      compLinear (tauLinear (R := R)) f :=
  tauLinear_naturality f

theorem test_maclane_footnote2_obstruction {R : Type} [CommRing R] {M : Type} [Module R M]
    (B : BilinearForm R M) (h : IsInvariant B (homothety (1 + 1 : R))) (x y : M) :
    (1 + 1 + 1 : R) * B.toFun x y = 0 :=
  homothety_two_invariant_scale_three B h x y

-- Bundled Module Category Reflection: ModuleCat R
open Exact.Return

theorem test_module_cat_id_comp {R : Type} [CommRing R] (M N : ModuleCat R) (f : M ⟶ N) :
    𝟙 M ≫ f = f :=
  IsLeftUnital.id_comp f

theorem test_module_cat_comp_id {R : Type} [CommRing R] (M N : ModuleCat R) (f : M ⟶ N) :
    f ≫ 𝟙 N = f :=
  IsRightUnital.comp_id f

end Tests.API
