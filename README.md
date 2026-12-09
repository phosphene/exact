# phosphene/exact: Autonomous Foundations of Mathematics

> *"Although the axiomatic form is the proper one in which to present a mathematical theory, we must not lose sight of the fact that an abstract system can only be fully appreciated when seen in relation to a more concrete background... Nothing, in our opinion, could be more undesirable than that this traditionally elegant subject should be allowed to take on the appearance of being merely a dressing-room in which algebra is decked out in geometrical phraseology."*  
> — G. T. Kneebone, *Algebraic Projective Geometry* (1952)

> *"Since a category consists of arrows, our subject could also be described as learning how to live without elements, using arrows instead."*  
> — Saunders Mac Lane, *Categories for the Working Mathematician* (1971)

A pure, standalone formalization of **Autonomous Mathematical Foundations, Category Theory, and Homological Algebra** in **Lean 4.36.0** (strictly zero Mathlib), built under the **Phosphene Discrete Form Theory (DFT)** quality standard.

---

## The Methodological Stance

In conventional interactive theorem proving, libraries frequently commit what G. T. Kneebone called the **"Dressing-Room Fallacy"**: abstract structures (`Category`, `TopologicalSpace`, `Scheme`) are declared at the summit, while elementary domains (order theory, monoids, vector spaces) are treated as disposable downstream toys.

`phosphene/exact` inverts this:
1. **Autonomous Ground (Tier I):** Elementary domains (Order, Words, Naturality) are developed with **strictly zero category theory imports**.
2. **The Comparative Ring-Move (Tier II):** Higher abstractions are never introduced until multiple concrete domains sustain the identical formal laws side-by-side.
3. **Erlangen Stratification (Tier III):** Structures detach into atomic operational layers, guarded by positive realizations and limiting counter-models.
4. **Cartesian Reflective Coordinates (Tier IV):** Abstract arrows are paired with formal internal paths (`Path`) and word trees.
5. **Meserve Returnability (Tiers V–VI):** Higher categories must deductively re-derive, unify, and restrict back to the ground.

*For the complete historical derivation and formal laws, see [`docs/GENEALOGY_AND_TIER1_ARCHITECTURE.md`](docs/GENEALOGY_AND_TIER1_ARCHITECTURE.md).*

---

## Architectural Hierarchy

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
               Domain A: Order (Witnesses, Cones, Lattices, Galois)
               Domain B: Words (Magmas, Semigroups, Free Monoids X*)
               Domain C: Naturality (Modules, Duals V*, Evaluation ev_V)
               Domain D: Types (Cartesian Pairing, Sums, Currying)
                                      │
                                      ▼
                      [MESERVE DEDUCTIVE RETURNABILITY]
          Thin Categories ──> Posets · Enriched Categories ──> Duals
```

---

## Verification & Build Gates

All code in `phosphene/exact` is verified continuously against four DFT quality gates:

* **Gate 1 (Hygiene):** Zero `sorry`/`admit` stubs, strictly valid UTF-8.
* **Gate 2 (Compilation):** Lake compilation under `-DwarningAsError=true`.
* **Gate 3 (Reflection):** Compile-time reflection tests in `Tests/Reflection/`.
* **Gate 4 (Axioms):** Environment metaprogramming audit verifying zero `sorryAx` and a minimal foundation:
  $$\text{Axiom Footprint} \subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$$

### Quickstart

```bash
# Build the library under -DwarningAsError=true
lake build

# Run all reflection and axiom verification gates
lake test
```

---

## Documentation Index

* **Foundational Charter & Genealogy:** [`docs/GENEALOGY_AND_TIER1_ARCHITECTURE.md`](docs/GENEALOGY_AND_TIER1_ARCHITECTURE.md) — Kneebone detachment, Klein's Erlangen program, and Meserve returnability.
* **Domain A (Order Theory) Specification:** [`docs/DOMAIN_A_SPECIFICATION.md`](docs/DOMAIN_A_SPECIFICATION.md) — Two-stratum modularity and positive cone grounding.
