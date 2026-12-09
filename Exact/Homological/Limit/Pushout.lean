import Exact.Homological.Limit.Pushout.Universal
import Exact.Homological.Limit.Pushout.Epic
import Exact.Homological.Limit.Pushout.Construction
import Exact.Homological.Limit.Pushout.MonoDiff
import Exact.Homological.Limit.Pushout.Monic

/-!
# Exact.Homological.Limit.Pushout (Root Facade for Categorical Pushouts)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
- Chapter III.4 ("Products and Coproducts: Pushouts", p. 65)
- Chapter V.7 ("Colimits: Pushouts and Coequalizers", p. 115)
- Chapter VIII.4 ("Diagram Lemmas", pp. 203–204 & p. 207, Proposition 2 Dual)

Re-exports decomposed Pushout modules:
- `Exact.Homological.Limit.Pushout.Universal`: `IsPushout` universal cone structure.
- `Exact.Homological.Limit.Pushout.Epic`: Lemma V.7 pushout preserves epics (`pushout_epi_of_epi`).
- `Exact.Homological.Limit.Pushout.Construction`: Construction via biproducts and cokernels (`pushoutOfBiproductCokernel`).
- `Exact.Homological.Limit.Pushout.MonoDiff`: Monic property of biproduct difference arrow (`diff_is_mono_of_f_mono`).
- `Exact.Homological.Limit.Pushout.Monic`: Proposition 2 pushout preserves monics in abelian categories (`pushout_mono_of_mono_in_abelian`).
-/
