# phosphene/exact: Living Without Elements

> *"Since a category consists of arrows, our subject could also be described as learning how to live without elements, using arrows instead."*
> — Saunders Mac Lane, *Categories for the Working Mathematician* (1971, Preface p. vii)

A pure, standalone formalization of **Exact and Abelian Categories** in **Lean 4.36.0**, built under the **Phosphene Discrete Form Theory (DFT)** quality standard.

## Mathematical Scope & Pedigree
- **Saunders Mac Lane (1971):** *Categories for the Working Mathematician*, Chapter VIII ("Abelian Categories", pp. 190–210).
- **David A. Buchsbaum (1955):** *Exact categories and duality*, Trans. Amer. Math. Soc. 80.
- **Alexander Grothendieck (1957):** *Sur quelques points d'algèbre homologique*, Tôhoku Math. J. 9.

## Architectural & Methodological Foundations
- **Foundational Treatise & Methodology:** Detailed in [`docs/GENEALOGY_AND_TIER1_ARCHITECTURE.md`](docs/GENEALOGY_AND_TIER1_ARCHITECTURE.md).
- **Domain A Architectural Specification:** Detailed in [`docs/DOMAIN_A_SPECIFICATION.md`](docs/DOMAIN_A_SPECIFICATION.md) (revised six-module architecture: `Base` -> `Relation` -> `Ordering` -> `Lattice` -> `Galois` -> `Return`).
- **Genealogical Provenance:**
  - **G. T. Kneebone (1952, 1963):** *Algebraic Projective Geometry* and *Mathematical Logic and the Foundations of Mathematics* (the dialectic of realization, detachment by degrees, and the warning against the "dressing-room fallacy").
  - **Bruce E. Meserve (1953, 1955):** *Fundamental Concepts of Algebra* and *Fundamental Concepts of Geometry* (returnability via deductive re-derivation, order as transition witness).
  - **Garrett Birkhoff & Saunders Mac Lane (1941, 1967):** *A Survey of Modern Algebra* and *Algebra* (positive cones, lattices, words, coordinate-free duality).
  - **Samuel Eilenberg & Saunders Mac Lane (1945):** "General Theory of Natural Equivalences" (canonicity of double-dual evaluation as the birth of natural transformations).

## Architecture (The Five-Tier Evolution)
1. **Tier I (The Autonomous Ground):** Four self-contained concrete domains developed with zero category imports:
   - `Exact.Ground.Order`: Additive witnesses, positive cones, preorders vs. posets, lattices, Galois connections.
   - `Exact.Ground.Word`: Magmas, semigroups, monoids, free words $X^*$, two-sided congruences.
   - `Exact.Ground.Linear`: Modules, linear maps, duals $V^*$, double dual evaluation $\omega_V$.
   - `Exact.Ground.Type`: Cartesian pairing, sums, functional currying.
2. **Tier II (Comparative Recognition):** The "Ring-Move"—cross-domain structural alignment (transitivity vs. concatenation vs. composition).
3. **Tier III (The Atomic Erlangen Stratification):** Decomposed category primitives (`Quiver`, `HasId`, `HasComp`, `IsAssociative`, `IsUnital`, `Category`, `Op`).
4. **Tier IV (Cartesian Reflective Coordinates):** Formal syntax (`Path`, parenthesization trees, `evalFreeFunctor`).
5. **Tier V (Deductive Returnability):** Systematic restriction of higher categorical theorems to re-derive the Tier I ground.
6. **The Homological Engine:**
   - `Exact.Zero`: Initial/terminal objects, null objects (`IsZeroObject`), and zero morphisms $0 : A \longrightarrow B$.
   - `Exact.Kernel`: Equalizers with zero (`IsKernel`), coequalizers with zero (`IsCokernel`), normal monics/epis.
   - `Exact.Biproduct`: Binary biproducts (`Biproduct A B`, direct sums $A \oplus B$).
   - `Exact.Abelian`: Buchsbaum–Grothendieck–Mac Lane axioms (`IsAbelian`), $A / \ker f \cong \operatorname{im} f$.
   - `Exact.Limit.Pushout` & `Exact.Limit.Pullback`: Constructive direct-sum pullback/pushout squares.
   - `Exact.Diagram.Snake`: Pure arrow construction of the connecting homomorphism $\delta : \ker h \longrightarrow \operatorname{coker} f$.

## Quality Gates
1. **Gate 1 (Hygiene):** Typed source audit, valid UTF-8, zero stray control chars, zero `sorry`/`admit` stubs.
2. **Gate 2 (Compilation):** Lake 5.0 compilation under `-DwarningAsError=true`.
3. **Gate 3 (Reflection):** Compile-time `#guard` checks.
4. **Gate 4 (Soundness):** Metaprogramming environment audit over all `.olean` declarations—strictly foundational axioms (`propext`, `Classical.choice`, `Quot.sound`).
