import Exact.Category
import Exact.Morphism
import Exact.Zero
import Exact.Kernel
import Exact.Biproduct
import Exact.Abelian
import Exact.Sequence
import Exact.Preadditive
import Exact.Equalizer
import Exact.Galois
import Exact.Limit
import Exact.Diagram
import Exact.Free
import Exact.Functor
import Exact.Universal
import Exact.Ground.Order.Base

/-!
# Exact (Living Without Elements: Homological & Exact Categories)

A standalone formalization of Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter I.5 ("Monics, Epis, and Zeros", pp. 19–21),
Chapter VIII ("Abelian Categories", pp. 190–210), David A. Buchsbaum (1955), and Alexander Grothendieck (1957 Tôhoku),
grounded in the genealogical methodology of G. T. Kneebone (1963) and Birkhoff & Mac Lane (1941, 1967).

## Architecture & Submodules
- `Exact.Category`: Decomposed categorical primitives (`Quiver`, `HasId`, `HasComp`, `IsAssociativeComp`, `IsLeftUnital`, `IsRightUnital`, `IsUnital`, `Category`, `Op`, `Iso`).
- `Exact.Morphism`: Mac Lane § I.5 arrows without elements (`IsMono`, `IsEpi`, `HasLeftInverse`, `HasRightInverse`, split cancellation theorems, composition stability, idempotent splitting).
- `Exact.Zero`: Mac Lane § I.5 & § VIII.1 initial/terminal objects, null objects (`IsZeroObject`), uniqueness up to unique isomorphism (`zeroObjectIso`), zero morphisms `0 : A ⟶ B`, and the Independence Theorem (`zero_arrow_independent`).
- `Exact.Kernel`: Equalizers with zero (`IsKernel`), coequalizers with zero (`IsCokernel`), normal monics/epis, and proofs that kernels are monic and cokernels are epic.
- `Exact.Galois`: Mac Lane § VIII.1 (1)–(3) Kernel-Cokernel Galois connection (`galois_connection`), canonical factorization `f = q ≫ m` (`CanonicalFactorization`), Lemma 1 diagonal arrow (`lemma1_diagonal`), and proof that `q` is epic (`q_is_epi_of_normal_monos`).
- `Exact.Biproduct`: Binary biproducts (`Biproduct A B`, direct sums `A ⊕ B`, Mac Lane Theorem 2).
- `Exact.Abelian`: The Buchsbaum–Grothendieck–Mac Lane axioms (`IsAbelian`), Proposition 1 canonical factorization (`EpiMonicFactorization`), mediator (`prop1_mediator`), and the First Isomorphism Theorem (`coimage_iso_image`).
- `Exact.Sequence`: Complexes (`IsComplex`), short exact sequences (`ShortExactSequence`).
- `Exact.Preadditive`: Preadditive / Ab-categories with abelian group hom-sets and bilinear composition.
- `Exact.Equalizer`: General equalizers/coequalizers and their bi-directional equivalence with kernels/cokernels of differences.
- `Exact.Limit.Pullback`: Categorical pullbacks (`IsPullback`), pullback of monics is monic (`pullback_mono_of_mono`), preadditive biproduct kernel construction (`pullbackOfBiproductKernel`), and difference epicity (`diff_is_epi_of_f_epi`, Mac Lane VIII.4 Prop 2).
- `Exact.Limit.Pushout`: Categorical pushouts (`IsPushout`), pushout of epis is epi (`pushout_epi_of_epi`), preadditive biproduct cokernel construction (`pushoutOfBiproductCokernel`), difference monicity (`diff_is_mono_of_f_mono`), and pushout of monics is monic in abelian categories (`pushout_mono_of_mono_in_abelian`, Mac Lane VIII.4 Prop 2 Dual).
- `Exact.Diagram.FiveLemma`: The Short Five Lemma without elements: `short_five_mono` (monic half), `short_five_epi` (epic half), and `short_five_iso` (isomorphism synthesis, Mac Lane VIII.4 Lemma 1).
- `Exact.Diagram.Snake`: The Snake Lemma & Connecting Homomorphism: central spine (`SnakeConnectingData`), construction of the connecting arrow `δ : Ke h ⟶ Co f` (`snake_connecting_hom`, Mac Lane VIII.4, p. 207), and uniqueness (`snake_connecting_hom_unique`).
- `Exact.Free`: Layer 4 formal words and free categories (`Path`, `Path.append`, `Path.append_assoc`, `FreeCat`).
- `Exact.Functor`: Layer 5 decomposed functors and natural transformations (`Prefunctor`, `PreservesId`, `PreservesComp`, `Functor`, `IsNatural`, `NatTrans`, `evalFreeFunctor`).
- `Exact.Universal`: Layer 6 universal arrows and adjunctions (`IsUniversalArrow`, `IsUniversalArrowFrom`, `Adjunction`).
-/
