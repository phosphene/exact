import Exact.Category.Core
import Exact.Category.Morphism
import Exact.Homological.Zero
import Exact.Homological.Kernel
import Exact.Homological.Equalizer
import Exact.Homological.Galois.Factorization
import Exact.Homological.Galois.Diagonal

universe v u

/-!
# Exact.Homological.Galois.Epimorphism (Mac Lane Lemma 1: Epicity of Quotient Arrow)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter VIII.1 ("Kernels and Cokernels", pp. 193–194).

## Content
`q_is_epi_of_normal_monos`:
If every monomorphism is a kernel and equalizers exist, then the quotient arrow `q`
in the canonical factorization `f = q ≫ m` is an epimorphism.
-/

namespace Exact

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

namespace Galois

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
    rcases equalizers_exist r s with ⟨E, e, ⟨he⟩⟩
    let q' : X ⟶ E := he.lift cf.q hrq
    have hq'e : q' ≫ e = cf.q := he.lift_comm cf.q hrq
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
    rcases all_monos_kernels (e ≫ cf.m) with ⟨W', p', ⟨hm'Kernel⟩⟩
    have hFac' : q' ≫ (e ≫ cf.m) = f := by
      rw [← IsAssociative.assoc, hq'e, cf.fac]
    let diag := lemma1_diagonal f cf (e ≫ cf.m) p' hm'Kernel q' hFac'
    let t := diag.val
    have ht : t ≫ (e ≫ cf.m) = cf.m := diag.property.1
    have hte : t ≫ e = 𝟙 cf.imageObj := by
      apply hmMono.cancel_left
      calc
        (t ≫ e) ≫ cf.m = t ≫ (e ≫ cf.m) := by rw [IsAssociative.assoc]
        _ = cf.m := ht
        _ = 𝟙 cf.imageObj ≫ cf.m := (IsLeftUnital.id_comp cf.m).symm
    have heEpi : IsEpi e := by
      apply epi_of_right_inverse e t hte
    exact heEpi.cancel_right r s he.equalize

end Galois

end Exact
