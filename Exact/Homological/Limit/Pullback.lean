import Exact.Homological.Limit.Pullback.Universal
import Exact.Homological.Limit.Pullback.Monic
import Exact.Homological.Limit.Pullback.Construction
import Exact.Homological.Limit.Pullback.EpicDiff
import Exact.Homological.Limit.Pullback.Epic

/-!
# Exact.Homological.Limit.Pullback (Root Facade for Categorical Pullbacks)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
- Chapter III.4 ("Products and Coproducts", p. 71)
- Chapter V.7 ("Limits: Pullbacks and Equalizers", p. 115)
- Chapter VIII.4 ("Diagram Lemmas", pp. 203–204, Proposition 2)

Re-exports decomposed Pullback modules:
- `Exact.Homological.Limit.Pullback.Universal`: `IsPullback` universal cone structure.
- `Exact.Homological.Limit.Pullback.Monic`: Lemma V.7 pullback preserves monics (`pullback_mono_of_mono`).
- `Exact.Homological.Limit.Pullback.Construction`: Construction via biproducts and kernels (`pullbackOfBiproductKernel`).
- `Exact.Homological.Limit.Pullback.EpicDiff`: Epicity of biproduct difference arrow (`diff_is_epi_of_f_epi`).
- `Exact.Homological.Limit.Pullback.Epic`: Proposition 2 pullback preserves epics in abelian categories (`pullback_epi_of_epi`).
-/
