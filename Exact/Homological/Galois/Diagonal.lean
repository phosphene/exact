import Exact.Category.Core
import Exact.Category.Morphism
import Exact.Homological.Zero
import Exact.Homological.Kernel
import Exact.Homological.Galois.Factorization

universe v u

/-!
# Exact.Homological.Galois.Diagonal (Mac Lane Lemma 1: Diagonal Arrow and Uniqueness)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter VIII.1 ("Kernels and Cokernels", pp. 191–194).

## Content
- `lemma1_diagonal`: Diagonal factorization through any subobject factoring $f$.
- `lemma1_diagonal_unique`: Uniqueness of the diagonal morphism.
-/

namespace Exact

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

namespace Galois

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

end Galois

end Exact
