import Exact.Ground.Order.Base
import Exact.Ground.Order.Relation
import Exact.Ground.Order.WellOrdered
import Exact.Ground.Order.Ordering
import Exact.Ground.Order.Lattice
import Exact.Ground.Order.Galois
import Exact.Ground.Order.Return
import Exact.Ground.Algebra.Naturality
import Exact.Category.Core
import Exact.Category.Morphism
import Exact.Category.Product
import Exact.Category.TypeCat
import Exact.Category
import Exact.Syntax.Free
import Exact.Functor.Core
import Exact.Functor.Universal
import Exact.Functor.Representable
import Exact.Functor.Exact
import Exact.Functor
import Exact.Homological.Zero
import Exact.Homological.Preadditive
import Exact.Homological.Kernel
import Exact.Homological.Equalizer
import Exact.Homological.Biproduct
import Exact.Homological.Galois
import Exact.Homological.Abelian
import Exact.Homological.Complex
import Exact.Homological.Sequence
import Exact.Homological.Limit
import Exact.Homological.Diagram
import Exact.Return
import Exact.Model
import Exact.Tactics

/-!
# Exact: Autonomous Foundations of Mathematics (From Realization to Returnability)

A pure, standalone formalization of mathematical foundations, category theory, and homological
algebra in **Lean 4.36.0** (zero Mathlib), built under the **Phosphene Discrete Form Theory (DFT)**
quality standard.

## Methodological Charter & Epistemological Provenance
This library is structured around **G. T. Kneebone’s method of realization and detachment by degrees**
(*Algebraic Projective Geometry* 1952, *Mathematical Logic and the Foundations of Mathematics* 1963)
and **Bruce E. Meserve’s principle of Returnability via Deductive Re-Derivation**
(*Fundamental Concepts of Geometry* 1955, *Fundamental Concepts of Algebra* 1953).

We reject the "dressing-room fallacy" (Kneebone [SK52], p. 2) where category theory is introduced
*ex nihilo* and concrete mathematical structures are treated as disposable test fixtures.
Instead, mathematics is developed as networks of formal relations emerging from operational ground,
stratified by Klein's Erlangen hierarchy of invariance, equipped with Descartes-style reflective
coordinates, and validated by systematically restricting higher abstractions to re-derive the ground.

## Architectural Tiers
- **Tier I: The Autonomous Ground (`Exact.Ground`)**
  Concrete mathematical domains developed with strictly zero category imports:
  - `Exact.Ground.Order.Base`: The operational genesis of order (Meserve additive witnesses on `Nat`,
    Mac Lane commutative rings, positive cones, and boundary obstructions).
  - `Exact.Ground.Order.Relation`: Detached binary relations under Two-Stratum Modularity (Stratum A
    pure relational laws, converse duality, strict-to-weak conversion, trichotomy).
  - `Exact.Ground.Order.WellOrdered`: The Well-Ordering Principle ([BM41] § 1.4), decomposed into
    `Core`, `Minimal`, `Linearity`, `Gap` (Theorem 3), `Predecessor`, `Induction` (Theorem 4), and `Bounded`.
  - `Exact.Ground.Order.Ordering`: Assembled order structures ([BM41] Ch. XI.1), decomposed into
    `Core`, `Strict`, `Bridge`, `Equivalence`, `Quotient` (poset reflection), and `Models`.
  - `Exact.Ground.Order.Lattice`: Order duality and universal extrema ([BM41] Ch. XI.6-7), decomposed into
    `Dual`, `Universal`, `OrderLattice`, `Consistency`, `Hierarchy`, and `Realizations` (`Linear`, `Div`, `Set`, `Obstructions`).
  - `Exact.Ground.Order.Galois`: Galois connections and closure operators ([BM41] Ch. XI, XV), decomposed into
    `Map`, `Connection`, `UnitCounit`, `Closure`, `Preservation`, and `Realizations` (`Image`, `Bounds`).
  - `Exact.Ground.Order.Return`: Meserve return loops and valuation ideals ([Me55], Mac Lane 1936), decomposed into
    `Ring`, `Poset`, `FixedPoints`, and `Valuation`.
  - `Exact.Ground.Algebra.Naturality`: The grounded algebra of naturality ([BM41] Ch. VII, [EM45] Intro & §4),
    decomposed into `Module`, `Conjugate`, and `Invariance` (including Mac Lane 1945 Footnote 2).

- **Tier III: Atomic Erlangen Stratification (`Exact.Category`)**
  Atomic, unbundled categorical primitives satisfying Hilbertian axiomatic independence:
  - `Exact.Category.Core`: `Quiver`, `HasId`, `HasComp`, `IsAssociativeComp`, `IsLeftUnital`,
    `IsRightUnital`, `IsUnital`, `Category`, `Op`, `Iso`, `IsMono`, `IsEpi`.
  - `Exact.Category.Morphism`: Morphism properties without elements (split mono/epi, inverses, idempotents).

- **Tier IV: Cartesian Reflective Coordinates (`Exact.Syntax`)**
  Internal coordinate systems possessing mathematical structure reflecting the systems labelled:
  - `Exact.Syntax.Free`: Formal words over quivers (`Path`), word concatenation (`Path.append`),
    proof of associativity by pure structural word induction (`Path.append_assoc`), and `FreeCat`.

- **Tier V: Functors, Naturality, & Universality (`Exact.Functor`)**
  Graph morphisms unbundled from algebraic preservation laws, and external universal mapping:
  - `Exact.Functor.Core`: `Prefunctor`, `PreservesId`, `PreservesComp`, `Functor`, `IsNatural`,
    `NatTrans`, and the universal path evaluation functor `evalFreeFunctor`.
  - `Exact.Functor.Universal`: External universal arrows (`IsUniversalArrow`, `IsUniversalArrowFrom`)
    and hom-set natural bijection adjunctions (`Adjunction`).

- **Tier VI: The Homological Apex (`Exact.Homological`)**
  The diagrammatic and homological engine of abelian categories (Mac Lane CWM VIII, Buchsbaum 1955,
  Grothendieck 1957) executed purely through arrows without elements:
  - `Exact.Homological.Zero`: Null objects (`IsZeroObject`), uniqueness (`zeroObjectIso`), zero morphisms,
    and the Independence Theorem (`zero_arrow_independent`).
  - `Exact.Homological.Preadditive`: Preadditive categories with abelian group hom-sets and bilinear composition.
  - `Exact.Homological.Kernel`: Equalizers with zero (`IsKernel`), coequalizers with zero (`IsCokernel`),
    normal monics and normal epis.
  - `Exact.Homological.Equalizer`: Equivalence between equalizers and difference kernels.
  - `Exact.Homological.Biproduct`: Binary direct sums (`Biproduct A B`, direct sums `A ⊕ B`).
  - `Exact.Homological.Galois`: Kernel-cokernel Galois connection and canonical epi-monic factorization.
  - `Exact.Homological.Abelian`: The Buchsbaum–Grothendieck–Mac Lane axioms (`IsAbelian`) and the First
    Isomorphism Theorem ($\operatorname{Coim} f \cong \operatorname{Im} f$).
  - `Exact.Homological.Complex`: 3-term complex slices, subquotient homology ($H^L$, $H^R$ with
    comparison $\omega$), and the Homology Functor $H^L : \mathbf{Comp}_3(C) \⥤ C$.
  - `Exact.Homological.Sequence`: Chain complexes and short exact sequences.
  - `Exact.Homological.Limit`: Categorical pullbacks and pushouts via direct sums and difference kernels/cokernels.
  - `Exact.Homological.Diagram`: The Short Five Lemma (`short_five_iso`), the Snake connecting homomorphism
    $\delta : \ker h \longrightarrow \operatorname{coker} f$ (`snake_connecting_hom`), and uniqueness.
-/
