# phosphene/exact: Autonomous Foundations of Mathematics

> *"Although the axiomatic form is the proper one in which to present a mathematical theory, we must not lose sight of the fact that an abstract system can only be fully appreciated when seen in relation to a more concrete background... Nothing, in our opinion, could be more undesirable than that this traditionally elegant subject should be allowed to take on the appearance of being merely a dressing-room in which algebra is decked out in geometrical phraseology."*
> — G. T. Kneebone, *Algebraic Projective Geometry* (1952, Introduction p. 2)

> *"Since a category consists of arrows, our subject could also be described as learning how to live without elements, using arrows instead."*
> — Saunders Mac Lane, *Categories for the Working Mathematician* (1971, Preface p. vii)

A pure, standalone formalization of **Autonomous Mathematical Foundations, Category Theory, and Homological Algebra** in **Lean 4.36.0** (strictly zero Mathlib), built under the **Phosphene Discrete Form Theory (DFT)** quality standard.

---

## I. Epistemological Charter & The Anti-Formalist Stance

In conventional interactive theorem proving, mathematical libraries almost universally succumb to what G. T. Kneebone diagnosed as the **"Dressing-Room Fallacy"**: abstract, high-level structures (`Category`, `TopologicalSpace`, `Scheme`) are declared at the very top of the hierarchy, and elementary domains (order theory, monoids, vector spaces) are treated as mere disposable test fixtures or downstream applications.

`phosphene/exact` inverts this paradigm. We adopt the complete foundational program of:
- **G. T. Kneebone (1952, 1963):** *The Method of Realization and Detachment by Degrees* ([SK52], [Kn63]).
- **Bruce E. Meserve (1953, 1955):** *Returnability via Deductive Re-Derivation* ([Me53], [Me55]).
- **Felix Klein (1872):** *The Erlangen Programme* (stratification by transformation groups).
- **David Hilbert (1899):** *Grundlagen der Geometrie* (axiomatic independence and boundary counter-models).
- **Garrett Birkhoff & Saunders Mac Lane (1941, 1967):** *A Survey of Modern Algebra* and *Algebra* (grounded concrete algebras, positive cones, words).
- **Samuel Eilenberg & Saunders Mac Lane (1945):** *"General Theory of Natural Equivalences"* (the double dual as the genetic origin of natural transformations).

### The Five Methodological Laws of the Program

1. **Law 1: Autonomous Ground (Tier I).**
   Concrete mathematical domains are developed as self-contained theories with **strictly zero category theory imports**. Every foundational theorem is proved using the native concepts of its own domain.
2. **Law 2: The Ring-Move (Comparative Recognition).**
   No higher abstraction is introduced until at least two materially distinct concrete domains (or two distinct internal subsystems) are placed side-by-side and shown to sustain the exact same formal laws.
3. **Law 3: Erlangen Stratification & Boundary Contracts.**
   Every structure is detached by degrees into atomic operational and relational layers. Theorems are proved at the widest level of symmetry (weakest axioms). Every axiomatic transition is guarded by a **boundary contract** documenting both positive realizations ("something more") and limiting counter-realizations ("something less").
4. **Law 4: Cartesian Reflective Coordinates.**
   Abstract structures are paired with internal coordinate systems that possess a mathematical structure reflecting the system labelled: composable paths (`Path`), binary parenthesization trees (`BinaryWord`), and representable hom-functors.
5. **Law 5: Meserve Returnability (Deductive Re-Derivation).**
   The principal goal in ascending to a higher abstraction governs topic selection. No abstraction is complete until it is **systematically restricted** to deductively re-derive, unify, and simplify the classical theorems of the supporting ground domains.

---

## II. The Multi-Tier Architectural Hierarchy

```
                          [TIER VI: THE HOMOLOGICAL APEX]
              Kernels ──> Biproducts ──> Abelian Categories (Coim ≅ Im)
                                      │
              Categorical Pullbacks & Pushouts ──> The Snake Lemma (δ)
                                      ▲
                                      │
               [TIER V: UNIVERSAL ARROWS, FUNCTORS, & ADJUNCTIONS]
                  Prefunctor ──> IsNatural ──> Universal ──> Adjunction
                                      ▲
                                      │
                     [TIER IV: REFLECTIVE COORDINATES]
                    Formal Words over Quivers (Path X Y)
                 Associativity by Word Induction (Zero Quotients)
                                      ▲
                                      │
                   [TIER III: ATOMIC ERLANGEN STRATIFICATION]
                 Quiver ──> HasId / HasComp ──> Independent Laws
                     Category ──> Duality (Op Swapping Unitality)
                                      ▲
                                      │
                    [TIER II: THE COMPARATIVE RING-MOVE]
                      Detachment Across Diverse Materials
                                      ▲
                                      │
                       [TIER I: THE AUTONOMOUS GROUND]
               Domain A: Order (Witnesses, Cones, Relations, Lattices)
               Domain B: Words (Magmas, Semigroups, Free Monoids X*)
               Domain C: Linear (Modules, Transposes, Double Dual ev_V)
               Domain D: Types (Cartesian Pairing, Sums, Currying)
                                      │
                                      ▼
               [TIER VII: MESERVE'S DEDUCTIVE RETURNABILITY]
                Thin Categories  ──> Deductively Re-derive Posets
                Single-Object    ──> Deductively Re-derive Monoids
                R-Linear Enriched──> Deductively Re-derive Double Dual
```

---

## III. Repository Layout

```
Exact/
├── Ground/                      # [TIER I: THE AUTONOMOUS GROUND (Zero Category Imports)]
│   └── Order/                   # Domain A: Order Theory
│       ├── Base.lean            # Additive witnesses on ℕ, CommRing, PositiveCone, boundary obstructions
│       ├── Relation.lean        # Detached raw binary relations R : α → α → Prop, converse, composition
│       ├── Ordering.lean        # Preorder, Poset, StrictOrder, LinearOrder, ℤ-divisibility, P/~
│       ├── Lattice.lean         # OrderDual Pᵒᵖ, universal extrema IsMeet and IsJoin
│       ├── Galois.lean          # Monotone maps, Galois connections, closure operators
│       └── Return.lean          # Internal returnability: recovering PositiveCone, Poset, closure
│
├── Category/                    # [TIER III: ATOMIC ERLANGEN STRATIFICATION]
│   ├── Core.lean                # Quiver, HasId, HasComp, IsAssociative, IsUnital, Category, Op, Iso
│   └── Morphism.lean            # Mac Lane § I.5 arrows without elements (Mono, Epi, Idempotents)
│
├── Syntax/                      # [TIER IV: CARTESIAN REFLECTIVE COORDINATES]
│   └── Free.lean                # Path, Path.append, Path.append_assoc (word induction), FreeCat
│
├── Functor/                     # [TIER V: FUNCTORS, NATURALITY, UNIVERSALITY]
│   ├── Core.lean                # Prefunctor, PreservesId, PreservesComp, Functor, IsNatural, NatTrans
│   └── Universal.lean           # IsUniversalArrow, IsUniversalArrowFrom, Adjunction
│
└── Homological/                 # [TIER VI: THE HOMOLOGICAL APEX (CWM Chapter VIII)]
    ├── Zero.lean                # Null objects (IsZeroObject), zero arrows, zero_arrow_independent
    ├── Preadditive.lean         # Preadditive categories with abelian group hom-sets
    ├── Kernel.lean              # Equalizers with zero (IsKernel), cokernels, normal monics/epis
    ├── Equalizer.lean           # Difference kernels and general equalizers
    ├── Biproduct.lean           # Binary direct sums (Biproduct A B, A ⊕ B)
    ├── Galois.lean              # Kernel-cokernel Galois connection, canonical factorization
    ├── Abelian.lean             # Buchsbaum-Grothendieck-Mac Lane axioms (IsAbelian, Coim ≅ Im)
    ├── Sequence.lean            # Chain complexes, short exact sequences
    ├── Limit/
    │   ├── Pullback.lean        # Biproduct difference pullbacks, mono preservation (Prop 2)
    │   └── Pushout.lean         # Biproduct difference pushouts, epi preservation (Prop 2 Dual)
    └── Diagram/
        ├── FiveLemma.lean       # Pure arrow Short Five Lemma (monic half, epic half, iso synthesis)
        └── Snake.lean           # The Snake Lemma connecting homomorphism δ : Ke h ⟶ Co f
```

---

## IV. Primary Verification Gates (Discrete Form Theory)

All code in `phosphene/exact` is verified continuously against four non-negotiable quality gates:

1. **Gate 1 (Source Tree Hygiene):**
   Typed source audit: strictly valid UTF-8, zero control characters, zero `sorry`/`admit` stubs across all modules.
2. **Gate 2 (Compilation):**
   Lake 5.0 compilation under `-DwarningAsError=true`.
3. **Gate 3 (Compile-Time Reflection):**
   Type-checking and evaluation reflection checks in `Tests/Reflection/ExactReflection.lean`.
4. **Gate 4 (Axiomatic Soundness):**
   Typed environment metaprogramming audit inspecting all declarations in compiled `.olean` artifacts. Axiom footprint is verified to be strictly foundational:
   $$\text{Axiom Footprint} \subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$$
   Strictly zero `sorryAx` or axiomatic leakage.

---

## V. Documentation Index

- **Genealogical Foundations & Methodology:** [`docs/GENEALOGY_AND_TIER1_ARCHITECTURE.md`](docs/GENEALOGY_AND_TIER1_ARCHITECTURE.md)
- **Domain A Detailed Architectural Specification:** [`docs/DOMAIN_A_SPECIFICATION.md`](docs/DOMAIN_A_SPECIFICATION.md)
