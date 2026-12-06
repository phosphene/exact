import Exact.Category.Core
import Exact.Category.Morphism
import Exact.Homological.Zero
import Exact.Homological.Kernel
import Exact.Homological.Preadditive
import Exact.Homological.Equalizer
import Exact.Homological.Biproduct
import Exact.Homological.Galois

universe v u

/-!
# Exact.Abelian (Abelian Categories: The Buchsbaum–Grothendieck–Mac Lane Axioms)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter VIII.3 ("Abelian Categories", pp. 198–202).

David A. Buchsbaum (1955), "Exact categories and duality".
Alexander Grothendieck (1957), "Sur quelques points d'algèbre homologique" (Tôhoku Math. J.).

## The Axiom System
A category $\mathcal{A}$ is **abelian** when:
1. It is an $\mathbf{Ab}$-category (preadditive, `Preadditive C`).
2. It has all binary biproducts (`HasBinaryBiproducts C`).
3. Every arrow has a kernel and a cokernel (`HasKernels C`, `HasCokernels C`).
4. Every monomorphism is a kernel (normal monics, `IsNormalMono`).
5. Every epimorphism is a cokernel (normal epis, `IsNormalEpi`).

## Fundamental Theorems Formalized
- **Mono + Epi $\implies$ Iso (Mac Lane VIII.3, p. 199):** Any morphism that is both monic and epi is an isomorphism (`iso_of_mono_epi`).
- **Epi + Monic Factorization (Mac Lane VIII.3 Proposition 1):**
  Every arrow $f : X ⟶ Y$ has an epi-monic factorization $f = e ≫ m$ where
  $m = \operatorname{ker}(\operatorname{coker} f) = \operatorname{im} f$ and
  $e = \operatorname{coker}(\operatorname{ker} f) = \operatorname{coim} f$.
- **Universal Morphism of Factorizations:**
  Given any commutative square $f ≫ h = g ≫ f'$ with factorizations $f = e ≫ m$ and $f' = e' ≫ m'$,
  there exists a unique mediator $k$ making both squares commute ($e ≫ k = g ≫ e'$ and $k ≫ m' = m ≫ h$).
- **The First Isomorphism Theorem for Categories:**
  The canonical comparison morphism between coimage and image is an isomorphism:
  $$\operatorname{coim} f \xrightarrow{\;\sim\;} \operatorname{im} f$$
-/

namespace Exact

variable {C : Type u} [Category.{v} C] [Preadditive C]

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

namespace Abelian

/-- In an abelian category, equalizers exist for any parallel pair of arrows,
    constructed via the kernel of their difference (Mac Lane VIII.1 & VIII.3). -/
def equalizerOfSub [IsAbelian C] {X Y : C} (r s : X ⟶ Y) :
    { E : C // ∃ (e : E ⟶ X), Nonempty (IsEqualizer e r s) } := by
  let K := HasKernels.ker (r - s)
  let k := HasKernels.kHom (r - s)
  have hk := HasKernels.is_kernel (r - s)
  have he : IsEqualizer k r s := equalizerOfKernelSub k r s hk
  exact ⟨K, k, ⟨he⟩⟩

/-- **Fundamental Theorem (Mac Lane VIII.3, p. 199):**
    In an abelian category, any arrow that is both monic and epi is an isomorphism. -/
theorem iso_of_mono_epi [IsAbelian C] {X Y : C} (f : X ⟶ Y) [hm : IsMono f] [he : IsEpi f] :
    Nonempty (Iso C X Y) := by
  have normMono := IsAbelian.normal_monos f
  rcases normMono.is_kernel_of with ⟨Z, g, ⟨hk⟩⟩
  have hZero : g = HasZeroMorphisms.zeroMap Y Z := by
    apply he.cancel_right
    rw [hk.comp_zero, HasZeroMorphisms.comp_zero]
  -- Since g = 0, the identity 𝟙 Y is a competitor to the kernel lift
  have hIdComp : 𝟙 Y ≫ g = HasZeroMorphisms.zeroMap Y Z := by
    rw [hZero, HasZeroMorphisms.comp_zero]
  let invArrow := hk.lift (𝟙 Y) hIdComp
  have hInvLeft : invArrow ≫ f = 𝟙 Y := hk.lift_comm (𝟙 Y) hIdComp
  have hInvRight : f ≫ invArrow = 𝟙 X := by
    apply hm.cancel_left
    rw [IsAssociative.assoc, hInvLeft, IsLeftUnital.id_comp, IsRightUnital.comp_id]
  exact ⟨⟨f, invArrow, hInvRight, hInvLeft⟩⟩

/-- **Kernel Equivalence via Monic (Mac Lane VIII.3 Prop 1 Proof):**
    If `m` is monic and `f = e ≫ m`, any kernel of `e ≫ m` is a kernel of `e`. -/
def kernelOfCompMono {X Y I : C} (e : X ⟶ I) (m : I ⟶ Y) (hm : IsMono m)
    {K : C} (k : K ⟶ X) (hk : IsKernel k (e ≫ m)) : IsKernel k e where
  comp_zero := by
    apply hm.cancel_left
    calc
      (k ≫ e) ≫ m = k ≫ (e ≫ m) := by rw [IsAssociative.assoc]
      _ = HasZeroMorphisms.zeroMap K Y := hk.comp_zero
      _ = HasZeroMorphisms.zeroMap K I ≫ m := (HasZeroMorphisms.zero_comp m).symm
  lift := fun {Q} w hw =>
    have hwf : w ≫ (e ≫ m) = HasZeroMorphisms.zeroMap Q Y := by
      calc
        w ≫ (e ≫ m) = (w ≫ e) ≫ m := by rw [← IsAssociative.assoc]
        _ = HasZeroMorphisms.zeroMap Q I ≫ m := by rw [hw]
        _ = HasZeroMorphisms.zeroMap Q Y := HasZeroMorphisms.zero_comp m
    hk.lift w hwf
  lift_comm := fun {Q} w hw =>
    have hwf : w ≫ (e ≫ m) = HasZeroMorphisms.zeroMap Q Y := by
      calc
        w ≫ (e ≫ m) = (w ≫ e) ≫ m := by rw [← IsAssociative.assoc]
        _ = HasZeroMorphisms.zeroMap Q I ≫ m := by rw [hw]
        _ = HasZeroMorphisms.zeroMap Q Y := HasZeroMorphisms.zero_comp m
    hk.lift_comm w hwf
  uniq := fun {Q} w hw l hl =>
    have hwf : w ≫ (e ≫ m) = HasZeroMorphisms.zeroMap Q Y := by
      calc
        w ≫ (e ≫ m) = (w ≫ e) ≫ m := by rw [← IsAssociative.assoc]
        _ = HasZeroMorphisms.zeroMap Q I ≫ m := by rw [hw]
        _ = HasZeroMorphisms.zeroMap Q Y := HasZeroMorphisms.zero_comp m
    hk.uniq w hwf l hl

/-- **Proposition 1 Factorization (Mac Lane VIII.3, p. 199):**
    In an abelian category, every arrow `f : X ⟶ Y` has a factorization
    `f = e ≫ m` with `m` monic, `e` epic, `m = ker (coker f)`, and `e = coker (ker f)`. -/
structure EpiMonicFactorization [IsAbelian C] {X Y : C} (f : X ⟶ Y) where
  imObj : C
  m : imObj ⟶ Y
  hmMono : IsMono m
  e : X ⟶ imObj
  heEpi : IsEpi e
  fac : e ≫ m = f
  cokerObj : C
  p : Y ⟶ cokerObj
  hp : IsCokernel f p
  hmKer : IsKernel m p
  kerObj : C
  k : kerObj ⟶ X
  hk : IsKernel k f
  heCoker : IsCokernel k e

/-- In an abelian category, every arrow admits an `EpiMonicFactorization` (Mac Lane VIII.3 Prop 1). -/
noncomputable def epiMonicFactorization [IsAbelian C] {X Y : C} (f : X ⟶ Y) :
    EpiMonicFactorization f := by
  -- 1. Take p = coker f
  let Q := HasCokernels.coker f
  let p := HasCokernels.cHom f
  have hp := HasCokernels.is_cokernel f
  -- 2. Take m = ker p = ker (coker f)
  let I := HasKernels.ker p
  let m := HasKernels.kHom p
  have hm := HasKernels.is_kernel p
  have hmMono : IsMono m := kernel_is_mono m p hm
  -- 3. Form canonical factorization f = e ≫ m
  let cf := Galois.canonicalFactorOf f p hp m hm
  let e := cf.q
  have hFac : e ≫ m = f := cf.fac
  -- 4. Prove e is epic via Lemma 1
  have all_monos_kernels : ∀ {A B : C} (μ : A ⟶ B) [IsMono μ],
      ∃ (W : C) (π : B ⟶ W), Nonempty (IsKernel μ π) := by
    intro A B μ hμ
    have normMono := IsAbelian.normal_monos μ
    rcases normMono.is_kernel_of with ⟨W, π, ⟨hK⟩⟩
    exact ⟨W, π, ⟨hK⟩⟩
  have equalizers_exist : ∀ {A B : C} (r s : A ⟶ B),
      ∃ (E : C) (eq : E ⟶ A), Nonempty (IsEqualizer eq r s) := by
    intro A B r s
    let eqSub := equalizerOfSub r s
    exact ⟨eqSub.val, eqSub.property.choose, eqSub.property.choose_spec⟩
  have heEpi : IsEpi e := Galois.q_is_epi_of_normal_monos f cf all_monos_kernels equalizers_exist
  -- 5. Take k = ker f
  let K := HasKernels.ker f
  let k := HasKernels.kHom f
  have hk := HasKernels.is_kernel f
  -- Since m is monic and e ≫ m = f, k is also a kernel of e!
  have hke : IsKernel k e := by
    have hFacKernel : IsKernel k (e ≫ m) := by
      rw [hFac]
      exact hk
    exact kernelOfCompMono e m hmMono k hFacKernel
  -- 6. Since e is epi, e is a cokernel of some arrow (normal_epis).
  have normEpi := IsAbelian.normal_epis e
  have hEx : ∃ (W : C) (u : W ⟶ X), Nonempty (IsCokernel u e) := normEpi.is_cokernel_of
  let W := Classical.choose hEx
  have hEx' := Classical.choose_spec hEx
  let u := Classical.choose hEx'
  have huNonempty := Classical.choose_spec hEx'
  let huCoker : IsCokernel u e := Classical.choice huNonempty
  have heCoker : IsCokernel k e := {
    zero_comp := hke.comp_zero
    desc := fun {W'} w hw =>
      have hu_comp_e : u ≫ e = HasZeroMorphisms.zeroMap W I := huCoker.zero_comp
      let u' := hke.lift u hu_comp_e
      have hu'Comm : u' ≫ k = u := hke.lift_comm u hu_comp_e
      have huw : u ≫ w = HasZeroMorphisms.zeroMap W W' := by
        calc
          u ≫ w = (u' ≫ k) ≫ w := by rw [← hu'Comm]
          _ = u' ≫ (k ≫ w) := by rw [IsAssociative.assoc]
          _ = u' ≫ HasZeroMorphisms.zeroMap K W' := by rw [hw]
          _ = HasZeroMorphisms.zeroMap W W' := HasZeroMorphisms.comp_zero u'
      huCoker.desc w huw
    desc_comm := fun {W'} w hw => by
      have hu_comp_e : u ≫ e = HasZeroMorphisms.zeroMap W I := huCoker.zero_comp
      let u' := hke.lift u hu_comp_e
      have hu'Comm : u' ≫ k = u := hke.lift_comm u hu_comp_e
      have huw : u ≫ w = HasZeroMorphisms.zeroMap W W' := by
        calc
          u ≫ w = (u' ≫ k) ≫ w := by rw [← hu'Comm]
          _ = u' ≫ (k ≫ w) := by rw [IsAssociative.assoc]
          _ = u' ≫ HasZeroMorphisms.zeroMap K W' := by rw [hw]
          _ = HasZeroMorphisms.zeroMap W W' := HasZeroMorphisms.comp_zero u'
      exact huCoker.desc_comm w huw
    uniq := fun {W'} w hw l hl => by
      have hu_comp_e : u ≫ e = HasZeroMorphisms.zeroMap W I := huCoker.zero_comp
      let u' := hke.lift u hu_comp_e
      have hu'Comm : u' ≫ k = u := hke.lift_comm u hu_comp_e
      have huw : u ≫ w = HasZeroMorphisms.zeroMap W W' := by
        calc
          u ≫ w = (u' ≫ k) ≫ w := by rw [← hu'Comm]
          _ = u' ≫ (k ≫ w) := by rw [IsAssociative.assoc]
          _ = u' ≫ HasZeroMorphisms.zeroMap K W' := by rw [hw]
          _ = HasZeroMorphisms.zeroMap W W' := HasZeroMorphisms.comp_zero u'
      have hDescComm := huCoker.desc_comm w huw
      apply heEpi.cancel_right
      rw [hl, hDescComm]
  }
  exact {
    imObj := I
    m := m
    hmMono := hmMono
    e := e
    heEpi := heEpi
    fac := hFac
    cokerObj := Q
    p := p
    hp := hp
    hmKer := hm
    kerObj := K
    k := k
    hk := hk
    heCoker := heCoker
  }

/-- **Proposition 1 Uniqueness & Functoriality (Mac Lane VIII.3, p. 199–200):**
    Given any commutative square `f ≫ h = g ≫ f'` and factorizations
    `f = e ≫ m` and `f' = e' ≫ m'`, there exists a unique diagonal mediator `k`
    such that `e ≫ k = g ≫ e'` and `k ≫ m' = m ≫ h`. -/
def prop1_mediator [IsAbelian C] {X Y X' Y' : C} (f : X ⟶ Y) (f' : X' ⟶ Y')
    (fact : EpiMonicFactorization f) (fact' : EpiMonicFactorization f')
    (g : X ⟶ X') (h : Y ⟶ Y') (hComm : f ≫ h = g ≫ f') :
    { k : fact.imObj ⟶ fact'.imObj // fact.e ≫ k = g ≫ fact'.e ∧ k ≫ fact'.m = fact.m ≫ h } := by
  have hZero : fact.k ≫ (g ≫ fact'.e) = HasZeroMorphisms.zeroMap fact.kerObj fact'.imObj := by
    have hComp : (fact.k ≫ (g ≫ fact'.e)) ≫ fact'.m = HasZeroMorphisms.zeroMap fact.kerObj Y' := by
      calc
        (fact.k ≫ (g ≫ fact'.e)) ≫ fact'.m
          = (fact.k ≫ g) ≫ (fact'.e ≫ fact'.m) := by
            rw [← IsAssociative.assoc, ← IsAssociative.assoc, IsAssociative.assoc fact.k g fact'.e]
        _ = (fact.k ≫ g) ≫ f' := by rw [fact'.fac]
        _ = fact.k ≫ (g ≫ f') := by rw [IsAssociative.assoc]
        _ = fact.k ≫ (f ≫ h) := by rw [← hComm]
        _ = (fact.k ≫ f) ≫ h := by rw [← IsAssociative.assoc]
        _ = HasZeroMorphisms.zeroMap fact.kerObj Y ≫ h := by rw [fact.hk.comp_zero]
        _ = HasZeroMorphisms.zeroMap fact.kerObj Y' := HasZeroMorphisms.zero_comp h
    have hMono' := fact'.hmMono
    apply hMono'.cancel_left
    calc
      (fact.k ≫ (g ≫ fact'.e)) ≫ fact'.m = HasZeroMorphisms.zeroMap fact.kerObj Y' := hComp
      _ = HasZeroMorphisms.zeroMap fact.kerObj fact'.imObj ≫ fact'.m := (HasZeroMorphisms.zero_comp fact'.m).symm
  let k := fact.heCoker.desc (g ≫ fact'.e) hZero
  have hek : fact.e ≫ k = g ≫ fact'.e := fact.heCoker.desc_comm (g ≫ fact'.e) hZero
  have hkm' : k ≫ fact'.m = fact.m ≫ h := by
    have heEpi := fact.heEpi
    apply heEpi.cancel_right
    calc
      fact.e ≫ (k ≫ fact'.m) = (fact.e ≫ k) ≫ fact'.m := by rw [← IsAssociative.assoc]
      _ = (g ≫ fact'.e) ≫ fact'.m := by rw [hek]
      _ = g ≫ (fact'.e ≫ fact'.m) := by rw [IsAssociative.assoc]
      _ = g ≫ f' := by rw [fact'.fac]
      _ = f ≫ h := hComm.symm
      _ = (fact.e ≫ fact.m) ≫ h := by rw [fact.fac]
      _ = fact.e ≫ (fact.m ≫ h) := by rw [IsAssociative.assoc]
  exact ⟨k, hek, hkm'⟩

/-- **Uniqueness of Proposition 1 Mediator:** -/
theorem prop1_mediator_unique [IsAbelian C] {X Y : C} {X' Y' : C} (f : X ⟶ Y) (_f' : X' ⟶ Y')
    (fact : EpiMonicFactorization f) (fact' : EpiMonicFactorization _f')
    (k₁ k₂ : fact.imObj ⟶ fact'.imObj)
    (h₁ : fact.e ≫ k₁ = fact.e ≫ k₂) : k₁ = k₂ := by
  have heEpi := fact.heEpi
  exact heEpi.cancel_right k₁ k₂ h₁

/-- **The First Isomorphism Theorem for Categories (Mac Lane VIII.3, p. 200):**
    In an abelian category, any two epi-monic factorizations of an arrow `f`
    are uniquely isomorphic. In particular, the coimage `coim f` is naturally isomorphic
    to the image `im f`. -/
noncomputable def coimage_iso_image [IsAbelian C] {X Y : C} (f : X ⟶ Y)
    (fact₁ fact₂ : EpiMonicFactorization f) : Iso C fact₁.imObj fact₂.imObj := by
  have hIdComm : f ≫ 𝟙 Y = 𝟙 X ≫ f := by
    rw [IsRightUnital.comp_id, IsLeftUnital.id_comp]
  let med12 := prop1_mediator f f fact₁ fact₂ (𝟙 X) (𝟙 Y) hIdComm
  let med21 := prop1_mediator f f fact₂ fact₁ (𝟙 X) (𝟙 Y) hIdComm
  let k12 := med12.val
  let k21 := med21.val
  have hInvLeft : k12 ≫ k21 = 𝟙 fact₁.imObj := by
    apply fact₁.heEpi.cancel_right
    calc
      fact₁.e ≫ (k12 ≫ k21) = (fact₁.e ≫ k12) ≫ k21 := by rw [← IsAssociative.assoc]
      _ = (𝟙 X ≫ fact₂.e) ≫ k21 := by rw [med12.property.1]
      _ = fact₂.e ≫ k21 := by rw [IsLeftUnital.id_comp]
      _ = 𝟙 X ≫ fact₁.e := med21.property.1
      _ = fact₁.e := by rw [IsLeftUnital.id_comp]
      _ = fact₁.e ≫ 𝟙 fact₁.imObj := (IsRightUnital.comp_id fact₁.e).symm
  have hInvRight : k21 ≫ k12 = 𝟙 fact₂.imObj := by
    apply fact₂.heEpi.cancel_right
    calc
      fact₂.e ≫ (k21 ≫ k12) = (fact₂.e ≫ k21) ≫ k12 := by rw [← IsAssociative.assoc]
      _ = (𝟙 X ≫ fact₁.e) ≫ k12 := by rw [med21.property.1]
      _ = fact₁.e ≫ k12 := by rw [IsLeftUnital.id_comp]
      _ = 𝟙 X ≫ fact₂.e := med12.property.1
      _ = fact₂.e := by rw [IsLeftUnital.id_comp]
      _ = fact₂.e ≫ 𝟙 fact₂.imObj := (IsRightUnital.comp_id fact₂.e).symm
  exact ⟨k12, k21, hInvLeft, hInvRight⟩

end Abelian

end Exact
