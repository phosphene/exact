import Exact.Category.Core
import Exact.Category.Morphism
import Exact.Homological.Zero
import Exact.Homological.Kernel
import Exact.Homological.Equalizer

universe v u

/-!
# Exact.Galois (The Kernel–Cokernel Galois Connection & Canonical Factorization)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter VIII.1 ("Kernels and Cokernels", pp. 191–194).

> *"For each object c ∈ C, the set P_c of all arrows f with codomain c has a preorder ⪯,
> with g ⪯ f defined to mean that g factors through f (i.e. g = f ≫ g' for some arrow g')...
> Dually, the set Q^c of all arrows u with domain c is preordered, with u ⪯ v when v
> factors through u (v = v' ≫ u for some v').
> Then the definitions of kernel and cokernel state that:
>   f ⪯ ker u ↔ u ≫ f = 0 ↔ coker f ⪯ u.  (1)
> These logical equivalences state exactly that the functions:
>   ker : Q^c ⟶ P_c   and   coker : P_c ⟶ Q^c
> define a Galois connection from the preorder Q^c to the preorder P_c."*

## Mathematical Structure
1. **Preorders of Inbound and Outbound Arrows:**
   - Inbound arrows `f : A ⟶ C` under factoring relation: `g ⪯Inbound f` if `∃ h, h ≫ f = g`.
   - Outbound arrows `u : C ⟶ B` under factoring relation: `u ⪯Outbound v` if `∃ h, u ≫ h = v`.
2. **The Fundamental Galois Equivalence (Formula (1)):**
   Given `f : A ⟶ X` and `u : X ⟶ Y`:
   `InboundFactor f (ker u) ↔ f ≫ u = 0 ↔ OutboundFactor (coker f) u`.
3. **Canonical Factorization (Mac Lane VIII.1 (2)):**
   For any arrow `f : X ⟶ Y`:
   `f = q ≫ m` where `m = ker (coker f)`.
4. **Lemma 1 (Universality of Canonical Factorization & Epicity of `q`):**
   - If `f = q' ≫ m'` where `m'` is a kernel of some `p'`, then `m` factors uniquely
     through `m'` via a diagonal arrow `t` with `m = t ≫ m'` and `q' = q ≫ t`.
   - **Theorem (Mac Lane VIII.1 Lemma 1):** If every monic in `C` is a kernel and equalizers exist,
     then `q` is an epimorphism, making `f = q ≫ m` an epi-monic factorization.
-/

namespace Exact

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- The factoring preorder on inbound arrows to `X`: `g ⪯Inbound f` if `g` factors through `f`. -/
def InboundFactor {A B X : C} (g : A ⟶ X) (f : B ⟶ X) : Prop :=
  ∃ (h : A ⟶ B), h ≫ f = g

/-- The factoring preorder on outbound arrows from `X`: `u ⪯Outbound v` if `v` factors through `u`. -/
def OutboundFactor {X A B : C} (u : X ⟶ A) (v : X ⟶ B) : Prop :=
  ∃ (h : A ⟶ B), u ≫ h = v

namespace Galois

/-- **Theorem (Mac Lane VIII.1, Formula (1)):**
    `f` factors through `ker u` if and only if `f ≫ u = 0`. -/
theorem factor_kernel_iff {A X Y : C} (f : A ⟶ X) (u : X ⟶ Y)
    {K : C} (k : K ⟶ X) (hk : IsKernel k u) :
    InboundFactor f k ↔ f ≫ u = HasZeroMorphisms.zeroMap A Y := by
  constructor
  · rintro ⟨h, rfl⟩
    rw [IsAssociative.assoc, hk.comp_zero, HasZeroMorphisms.comp_zero]
  · intro hZero
    exact ⟨hk.lift f hZero, hk.lift_comm f hZero⟩

/-- **Theorem (Mac Lane VIII.1, Formula (1) Dual):**
    `v` factors through `coker f` if and only if `f ≫ v = 0`. -/
theorem factor_cokernel_iff {A X Y : C} (f : A ⟶ X) (v : X ⟶ Y)
    {Q : C} (p : X ⟶ Q) (hp : IsCokernel f p) :
    OutboundFactor p v ↔ f ≫ v = HasZeroMorphisms.zeroMap A Y := by
  constructor
  · rintro ⟨h, rfl⟩
    rw [← IsAssociative.assoc, hp.zero_comp, HasZeroMorphisms.zero_comp]
  · intro hZero
    exact ⟨hp.desc v hZero, hp.desc_comm v hZero⟩

/-- **The Core Galois Connection Equivalence (Mac Lane VIII.1 (1)):**
    `InboundFactor f (ker u) ↔ OutboundFactor (coker f) u`. -/
theorem galois_connection {A X Y : C} (f : A ⟶ X) (u : X ⟶ Y)
    {K : C} (k : K ⟶ X) (hk : IsKernel k u)
    {Q : C} (p : X ⟶ Q) (hp : IsCokernel f p) :
    InboundFactor f k ↔ OutboundFactor p u := by
  rw [factor_kernel_iff f u k hk]
  rw [factor_cokernel_iff f u p hp]

/-- The canonical factorization of an arrow `f : X ⟶ Y`:
    `f = q ≫ m` where `m = ker (coker f)` (Mac Lane VIII.1 (2)). -/
structure CanonicalFactorization {X Y : C} (f : X ⟶ Y) where
  cokerObj : C
  p : Y ⟶ cokerObj
  hp : IsCokernel f p
  imageObj : C
  m : imageObj ⟶ Y
  hm : IsKernel m p
  q : X ⟶ imageObj
  fac : q ≫ m = f

/-- Any arrow `f` into an object admitting a cokernel whose cokernel arrow admits a kernel
    has a canonical factorization `f = q ≫ m` with `m = ker (coker f)` (Mac Lane VIII.1 (2)). -/
def canonicalFactorOf {X Y : C} (f : X ⟶ Y)
    {Q : C} (p : Y ⟶ Q) (hp : IsCokernel f p)
    {I : C} (m : I ⟶ Y) (hm : IsKernel m p) : CanonicalFactorization f where
  cokerObj := Q
  p := p
  hp := hp
  imageObj := I
  m := m
  hm := hm
  q := hm.lift f hp.zero_comp
  fac := hm.lift_comm f hp.zero_comp

/-- **Lemma 1 (Mac Lane VIII.1, p. 193):**
    If `f = q ≫ m` is the canonical factorization `m = ker (coker f)`,
    and `f = q' ≫ m'` where `m'` is a kernel of some `p'`,
    then `m` factors uniquely through `m'` via a diagonal arrow `t`
    with `m = t ≫ m'` and `q' = q ≫ t`. -/
def lemma1_diagonal {X Y : C} (f : X ⟶ Y)
    (cf : CanonicalFactorization f)
    {I' : C} (m' : I' ⟶ Y) {Z : C} (p' : Y ⟶ Z) (hm' : IsKernel m' p')
    (q' : X ⟶ I') (hFac' : q' ≫ m' = f) :
    { t : cf.imageObj ⟶ I' // t ≫ m' = cf.m ∧ q' = cf.q ≫ t } := by
  have hp'f : f ≫ p' = HasZeroMorphisms.zeroMap X Z := by
    calc
      f ≫ p' = (q' ≫ m') ≫ p' := by rw [hFac']
      _ = q' ≫ (m' ≫ p') := by rw [IsAssociative.assoc]
      _ = q' ≫ HasZeroMorphisms.zeroMap I' Z := by rw [hm'.comp_zero]
      _ = HasZeroMorphisms.zeroMap X Z := by rw [HasZeroMorphisms.comp_zero]
  let w : cf.cokerObj ⟶ Z := cf.hp.desc p' hp'f
  have hw : cf.p ≫ w = p' := cf.hp.desc_comm p' hp'f
  have hmp' : cf.m ≫ p' = HasZeroMorphisms.zeroMap cf.imageObj Z := by
    calc
      cf.m ≫ p' = cf.m ≫ (cf.p ≫ w) := by rw [hw]
      _ = (cf.m ≫ cf.p) ≫ w := by rw [← IsAssociative.assoc]
      _ = HasZeroMorphisms.zeroMap cf.imageObj cf.cokerObj ≫ w := by rw [cf.hm.comp_zero]
      _ = HasZeroMorphisms.zeroMap cf.imageObj Z := by rw [HasZeroMorphisms.zero_comp]
  let t : cf.imageObj ⟶ I' := hm'.lift cf.m hmp'
  have ht : t ≫ m' = cf.m := hm'.lift_comm cf.m hmp'
  have hqt : (cf.q ≫ t) ≫ m' = q' ≫ m' := by
    calc
      (cf.q ≫ t) ≫ m' = cf.q ≫ (t ≫ m') := by rw [IsAssociative.assoc]
      _ = cf.q ≫ cf.m := by rw [ht]
      _ = f := cf.fac
      _ = q' ≫ m' := hFac'.symm
  have hm'Mono := kernel_is_mono m' p' hm'
  have hqEq : q' = cf.q ≫ t := by
    apply hm'Mono.cancel_left
    exact hqt.symm
  exact ⟨t, ht, hqEq⟩

/-- **Lemma 1 Cor: Uniqueness of diagonal arrow `t`** (Mac Lane VIII.1, p. 193). -/
theorem lemma1_diagonal_unique {X Y : C} (f : X ⟶ Y)
    (cf : CanonicalFactorization f)
    {I' : C} (m' : I' ⟶ Y) {Z : C} (p' : Y ⟶ Z) (hm' : IsKernel m' p')
    (t₁ t₂ : cf.imageObj ⟶ I')
    (ht₁ : t₁ ≫ m' = cf.m) (ht₂ : t₂ ≫ m' = cf.m) : t₁ = t₂ := by
  have hm'Mono := kernel_is_mono m' p' hm'
  apply hm'Mono.cancel_left
  rw [ht₁, ht₂]

/-- **Theorem (Mac Lane VIII.1 Lemma 1, p. 193-194):**
    If every monomorphism is a kernel, then the quotient arrow `q`
    in the canonical factorization `f = q ≫ m` is an epimorphism. -/
theorem q_is_epi_of_normal_monos {X Y : C} (f : X ⟶ Y)
    (cf : CanonicalFactorization f)
    (all_monos_kernels : ∀ {A B : C} (m : A ⟶ B) [IsMono m],
      ∃ (W : C) (p : B ⟶ W), Nonempty (IsKernel m p))
    (equalizers_exist : ∀ {A B : C} (r s : A ⟶ B),
      ∃ (E : C) (e : E ⟶ A), Nonempty (IsEqualizer e r s)) :
    IsEpi cf.q where
  cancel_right {Z} r s hrq := by
    -- Consider equalizer e of r and s
    rcases equalizers_exist r s with ⟨E, e, ⟨he⟩⟩
    -- cf.q factors through e as cf.q = q' ≫ e
    let q' : X ⟶ E := he.lift cf.q hrq
    have hq'e : q' ≫ e = cf.q := he.lift_comm cf.q hrq
    -- Let m' = e ≫ cf.m. Then m' is monic since e is monic (equalizer) and cf.m is monic (kernel)
    have heMono : IsMono e := by
      constructor
      intro W u v hEq
      have huEq : (u ≫ e) ≫ r = (u ≫ e) ≫ s := by
        rw [IsAssociative.assoc, he.equalize, ← IsAssociative.assoc]
      have huLift := he.uniq (u ≫ e) huEq u rfl
      have hvLift := he.uniq (u ≫ e) huEq v hEq.symm
      exact huLift.trans hvLift.symm
    have hmMono := kernel_is_mono cf.m cf.p cf.hm
    have hm'Mono : IsMono (e ≫ cf.m) := mono_comp e cf.m
    -- By assumption, m' is a kernel of some arrow p'
    rcases all_monos_kernels (e ≫ cf.m) with ⟨W', p', ⟨hm'Kernel⟩⟩
    -- We have f = cf.q ≫ cf.m = (q' ≫ e) ≫ cf.m = q' ≫ (e ≫ cf.m) = q' ≫ m'
    have hFac' : q' ≫ (e ≫ cf.m) = f := by
      rw [← IsAssociative.assoc, hq'e, cf.fac]
    -- By lemma1_diagonal, cf.m factors through m' as cf.m = t ≫ m' = t ≫ (e ≫ cf.m)
    let diag := lemma1_diagonal f cf (e ≫ cf.m) p' hm'Kernel q' hFac'
    let t := diag.val
    have ht : t ≫ (e ≫ cf.m) = cf.m := diag.property.1
    -- Since cf.m is monic: (t ≫ e) ≫ cf.m = 𝟙 ≫ cf.m => t ≫ e = 𝟙
    have hte : t ≫ e = 𝟙 cf.imageObj := by
      apply hmMono.cancel_left
      calc
        (t ≫ e) ≫ cf.m = t ≫ (e ≫ cf.m) := by rw [IsAssociative.assoc]
        _ = cf.m := ht
        _ = 𝟙 cf.imageObj ≫ cf.m := (IsLeftUnital.id_comp cf.m).symm
    -- Since e has a left inverse t, e is an epic (and also monic, so e is iso)
    have heEpi : IsEpi e := by
      apply epi_of_right_inverse e t hte
    -- Since e ≫ r = e ≫ s and e is epi, r = s!
    exact heEpi.cancel_right r s he.equalize

end Galois

end Exact
