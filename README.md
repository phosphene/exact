# phosphene/exact: Autonomous Foundations of Mathematics

> *"Although the axiomatic form is the proper one in which to present a mathematical theory, we must not lose sight of the fact that an abstract system can only be fully appreciated when seen in relation to a more concrete background... Nothing, in our opinion, could be more undesirable than that this traditionally elegant subject should be allowed to take on the appearance of being merely a dressing-room in which algebra is decked out in geometrical phraseology."*  
> — G. T. Kneebone, *Algebraic Projective Geometry* (1952)

> *"Since a category consists of arrows, our subject could also be described as learning how to live without elements, using arrows instead."*  
> — Saunders Mac Lane, *Categories for the Working Mathematician* (1971)

A pure, standalone, **100% computable** formalization of **Autonomous Mathematical Foundations, Category Theory, and Homological Algebra** in **Lean 4.36.0** (strictly zero external dependencies in `Exact/` — zero Mathlib, zero Batteries, zero Plausible, zero Aesop), engineered under the **Phosphene Design-for-Testability (DfT)** architecture.

---

## Why We Redesigned Around Design-for-Testability (DfT)

Following an empirical audit of our initial formalization, we refactored `phosphene/exact` around a single guiding rule: **every mathematical claim, module boundary, and tactic must be executably testable and kernel-verifiable** (PR #44). Specifically:

1. **100% Computable Core (0 `noncomputable`):** `Classical.choose` had crept into zero objects, `isoOfMonoEpi`, `short_five_iso`, and epi-monic factorizations, preventing runtime evaluation. We eliminated every `noncomputable` declaration across all `2,426` declarations in `Exact/`, upgrading theorems to return explicit computable witnesses (e.g., witness-preserving `short_five_iso` and computable `mkSnakeConnectingData`).
2. **Tightening Core Theorems Against Vacuity:** `IsAbelian` previously allowed `Empty` to satisfy it vacuously and hid normal mono/epi witnesses inside existentials. `IsAbelian` now extends `HasZeroObject C` with canonical computable normal monos/epis; `pullback_epi` and `pushout_mono` wire directly to `[IsAbelian C]`; `ShortExactSequence` is backed by `IsExact`; and `Conjugate R M` carries a full `Module R` instance with `tauLinear_naturality`.
3. **Kernel-Enforced Layer Isolation & Zero Core Dependencies:** `ModuleCat` was moved out of `Exact/Ground/` into `Exact/Return/` to restore Tier I Ground purity. `aesop` was removed completely; `batteries` and `plausible` are strictly isolated to `Tests/`. Both boundaries are enforced automatically against Lean's compiled module graph (`Tests/Audit/ModuleGraph.lean`).
4. **Scoped Micro-Tactics Over Monolithic Search:** Instead of opaque backtracking (`aesop`) or global `simp` sweeps, `Exact/Tactics/` provides deterministic, `scoped` micro-tactics (`order_squeeze`, `order_trans`, `cat_assoc`, `preadd_zero`, `eval_unfold`) with structured `PEA-ORDER-*` diagnostics and kernel `Expr` verification.
5. **Executable Models & Counter-Models (Including Abelian `FinVect p`):** Abstract homological theorems are exercised end-to-end on concrete computable models (`IntRing`, `ZMod`, `ZModField`, `FinSpace`, `ModuleCat`, and a full Gaussian-elimination proof of `IsAbelian (FinVect p)`), paired with formal boundary counter-models (`Tests/Models/CounterModels.lean`).
6. **Native 5-Layer `lake test` Over `grep`/Shell Checks:** Ad-hoc `grep` checks and shell scripts are not tests. All invariants—hygiene, module graph, axioms, computability, Batteries linters, `#guard` compute oracles, `Plausible` randomized property testing, and `Plausible` counterexample falsification—run as compiled Lean tests via `lake test`.

*For the complete rationale and architectural decision record, see [`docs/DESIGN_FOR_TESTABILITY_ARCHITECTURE.md`](docs/DESIGN_FOR_TESTABILITY_ARCHITECTURE.md).*

---

## Architecture & Methodological Design

`phosphene/exact` is structured around five constructive principles:

1. **Autonomous Ground (Tier I):** Elementary domains (`Exact/Ground/Order/`, `Exact/Ground/Algebra/Naturality/`) are formalized independently, with **strictly zero category theory imports** (kernel-verified).
2. **The Comparative Ring-Move (Tier II):** Higher abstractions are synthesized only after multiple concrete domains sustain the identical formal laws side-by-side.
3. **Erlangen Stratification (Tier III):** Structures detach into atomic operational layers (`Quiver`, `ArrowOps`, `Laws`, `Op`), verified against positive realizations and limiting counter-models.
4. **Cartesian Reflective Coordinates (Tier IV):** Abstract arrows are paired with formal internal paths (`Exact/Syntax/Free.lean`) and word induction.
5. **Meserve Returnability & Concrete Models (Tiers V–VI):** Categorical and homological constructions deductively return to ground structures (`Exact/Return/`) and execute directly on computable realizations (`Exact/Model/`, including `IsAbelian (FinVect p)`).

```text
                          [TIER VI: THE HOMOLOGICAL APEX]
            Zero Objects ──> Preadditive ──> Kernels / Biproducts
            Pullbacks & Pushouts ──> Abelian (Coim ≅ Im) ──> Five & Snake (δ)
                                       ▲
                                       │  (computably realized by)
                         [EXACT/MODEL & EXACT/RETURN]
         IsAbelian (FinVect p) via Gaussian Normal Form (P ≫ D_r ≫ Q = A)
         ModuleCat + Biproducts · IntRing · ZMod/ZModField · FinSpace (char 3)
                                       ▲
                                       │
                [TIER V: UNIVERSAL ARROWS, FUNCTORS, & ADJUNCTIONS]
                   Prefunctor ──> Functor ──> IsNatural ──> Universal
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
                        [TIER I: THE AUTONOMOUS GROUND]
                Domain A: Order (Base, Relation, Ordering, Lattice, Galois, Return)
                Domain C: Naturality (Modules, Conjugate R M, IteratedConjugate, Footnote 2)
                  (Strict Rule: ZERO category imports — enforced by ModuleGraph)
                                       │
               [EXACT/TACTICS: SCOPED DETERMINISTIC MICRO-TACTICS]
             order_squeeze · order_trans · cat_assoc · preadd_zero · eval_unfold
```

---

## 5-Layer Native Verification Suite (`lake test`)

All code in `phosphene/exact` is compiled under `-DwarningAsError=true` and verified by the native Lean `@[test_driver]` runner ([`Tests/Main.lean`](Tests/Main.lean)):

* **Layer 1a — Hygiene (`Tests/Audit/Hygiene.lean`):** Valid UTF-8, zero forbidden control characters, and a strict **`≤ 90`-line cap** on every `.lean` file in `Exact/` (183 modules).
* **Layer 1b — Kernel Module Graph (`Tests/Audit/ModuleGraph.lean`):** Inspects `env.allImportedModuleNames` to enforce Tier I Ground isolation (zero higher-tier imports in `Exact.Ground.*`) and core dependency purity (zero `Batteries`, `Plausible`, `Aesop`, or `Mathlib` in `Exact`).
* **Layer 1c — Kernel Axioms & Strict Computability (`Tests/Audit/Axioms.lean`):** Audits every `Exact` declaration (2,426 declarations) for zero `sorryAx`, foundational axiom footprint $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$, and **0 `noncomputable` declarations**.
* **Layer 1d — Static Linters (`Tests/Audit/Lint.lean`):** Runs 7 Batteries linters (`impossibleInstance`, `nonClassInstance`, `simpNF`, `simpComm`, `checkType`, `synTaut`, `unusedHavesSuffices`) over `Exact`.
* **Layer 2 — Executable Compute Oracles (`Tests/Compute/`):** Verifies exhaustive `ZMod 3/5/7` inverses, `tauLinear` naturality, the char-3 Footnote 2 witness, and `FinVect 5` homological computations (`computeNormalForm`, `epiMonicFactorization`, `coimage_iso_image`, non-diagonal `short_five_iso` matrix inverse, and a nontrivial Snake connecting homomorphism $\delta \neq 0$).
* **Layer 3a — `Plausible` Randomized Property Suites (`Tests/Properties/`):** 17 randomized property suites exercising `Int`, `ZMod 5/7`, `Nat` divisibility, `Path`, and `FinVect 5` matrix/homological laws (normal forms, kernels, cokernels, pullbacks, pushouts, epi-monic factorizations, random `short_five_iso` inverses).
* **Layer 3b — `Plausible` Counterexample Falsification (`Tests/Properties/Falsification.lean`):** Negatively tests false strengthenings, requiring `Plausible` to actively discover counterexamples (`ZMod 4` zero divisors, `FinVect 5` non-commutativity, char-3 `3a = 0`, rank additivity).
* **Layer 4 — Micro-Tactics, Counter-Models & API (`Tests/Tactics/`, `Tests/Models/`, `Tests/API/`):** Verifies `#guard_msgs` diagnostic codes (`PEA-ORDER-*`), kernel `Expr` proof-term structure (`order_squeeze` invoking `le_antisymm` directly), formal counter-models (`empty_not_abelian`, `zmod4_no_positive_cone`, `zmod3_nonzero_invariant_bilinear`, `bowtie_no_join`, `intDvd_not_antisymm`), and public API signatures.

### Quickstart

```bash
# Build the standalone Exact library and full test suite (-DwarningAsError=true)
lake build Exact Tests

# Execute all 5 native verification layers (audits, compute oracles, Plausible, falsification, tactics)
lake test
```

---

## Documentation Index

* **DfT Architecture & Reasons for Change:** [`docs/DESIGN_FOR_TESTABILITY_ARCHITECTURE.md`](docs/DESIGN_FOR_TESTABILITY_ARCHITECTURE.md) — Complete ADR for the 5-phase DfT refactoring, empirical rationale, repository map, and contributor invariants.
* **Foundational Charter & Genealogy:** [`docs/GENEALOGY_AND_TIER1_ARCHITECTURE.md`](docs/GENEALOGY_AND_TIER1_ARCHITECTURE.md) — Kneebone detachment, Klein's Erlangen program, Hilbertian boundary models, and Meserve returnability.
* **Domain A (Order Theory) Specification:** [`docs/DOMAIN_A_SPECIFICATION.md`](docs/DOMAIN_A_SPECIFICATION.md) — Generating order bases, detached relations, poset reflection, lattices, Galois connections, and internal returnability.
* **Domain A Completion & Grounded Ascent:** [`docs/DOMAIN_A_COMPLETION_AND_ASCENT_ARCHITECTURE.md`](docs/DOMAIN_A_COMPLETION_AND_ASCENT_ARCHITECTURE.md) — Synthesis of Domain A, Mac Lane 1936 valuation cuts, and the transition to grounded category theory.
* **1945 Genesis of Naturality:** [`docs/EM45_NATURALITY_GENESIS_AND_FOUNDATIONAL_TENSIONS.md`](docs/EM45_NATURALITY_GENESIS_AND_FOUNDATIONAL_TENSIONS.md) — Close reading of Eilenberg & Mac Lane (1945), double-dual simultaneity, and Footnote 2 obstructions.
* **Micro-Tactics & Grounded Naturality Redesign:** [`docs/TACTIC_AND_GROUNDED_NATURALITY_REDESIGN.md`](docs/TACTIC_AND_GROUNDED_NATURALITY_REDESIGN.md) — Design and implementation status of `Exact/Tactics/` and `Exact/Ground/Algebra/Naturality/`.
* **Elaboration Architecture Standard (PEA):** [`docs/ELABORATION_ARCHITECTURE_STANDARD.md`](docs/ELABORATION_ARCHITECTURE_STANDARD.md) — Standards for scoped syntax, deterministic elaboration, `PEA-*` diagnostics, and kernel `Expr` verification.
