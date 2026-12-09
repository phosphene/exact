# Phosphene Design-for-Testability (DfT) Architecture & Rationale

> **Status:** Implemented and enforced on `main` (PR #44).  
> **Scope:** Full architectural record of the 5-phase DfT refactoring of `phosphene/exact`, detailing the empirical findings that motivated each change, the resulting module and test architecture, and the kernel-enforced invariants.

---

## I. Why We Refactored: Empirical Findings & Reasons for Change

A repository-wide audit of `phosphene/exact` prior to PR #44 revealed that while the library already contained rich category-theoretic and homological formalizations, several subtle architectural defects had crept in. Treating those findings as empirical feedback led directly to a **Design-for-Testability (DfT)** redesign: *design every mathematical definition, theorem statement, tactic, and module boundary so that its claims can be tested executably, audited at the kernel level, and falsified when strengthened.*

### 1. Eliminating Hidden Noncomputability (`0 noncomputable` in `Exact/`)
- **What we found:** `Classical.choose` had silently leaked into core homological structures (`IsInitial`, `IsTerminal`, `IsZeroObject`, `isoOfMonoEpi`, `short_five_iso`, `epiMonicFactorization`, `coimage_iso_image`).
- **Why we changed it:** Noncomputable definitions cannot be evaluated on concrete models (`#guard`, `Plausible`, or executable oracles). Even when a theorem holds classically, hiding an inverse morphism or a factorization behind `Classical.choose` makes it impossible to test whether the construction actually computes the expected matrix or connecting map.
- **What we built:** Every construction in `Exact/` is now **100% computable** (witness-carrying data instead of opaque choice). `Tests/Audit/Axioms.lean` inspects every declaration in the compiled `Exact` environment via `Lean.isNoncomputable` and fails the build if even a single `noncomputable` declaration appears (`2,426` declarations audited, `0 noncomputable`).

### 2. Closing Vacuity & Weak Signatures in Core Homological Theorems
- **What we found:**
  - `IsAbelian` did not require `HasZeroObject C`, allowing the empty category `Empty` to satisfy `IsAbelian` vacuously, and phrased normal monos/epis via existential `∃` propositions rather than canonical kernel/cokernel data.
  - `short_five_iso` returned only an existential isomorphism (`∃ iso, ...`), discarding the witness `iso.hom = g`.
  - `pullback_epi_of_epi` and `pushout_mono_of_mono_in_abelian` carried unused parameters and indirect hypotheses rather than binding directly to `[IsAbelian C]`.
  - `ShortExactSequence` carried redundant fields without an explicit `IsExact` predicate, and the Snake Lemma required callers to supply `SnakeConnectingData` manually instead of constructing it computably.
  - `Conjugate R M` lacked a `Module R` instance, preventing `IteratedConjugate R M` from being a true double-dual module with a linear `tauLinear` naturality theorem.
- **Why we changed it:** Weak signatures hide bugs and prevent end-to-end execution. Tightening theorem statements forces the library's own abstractions to compose cleanly without manual plumbing.
- **What we built:**
  - `IsAbelian` (`Exact/Homological/Abelian/Core.lean`) extends `HasZeroObject C` and specifies canonical computable `normal_monos : IsKernel m (HasCokernels.cHom m)` and `normal_epis : IsCokernel (HasKernels.kHom p) p`.
  - `isoOfMonoEpi` and `short_five_iso` return witness-preserving subtypes (`{ iso : Iso C X Y // iso.hom = f }` / `iso.hom = g`).
  - `mkSnakeConnectingData` (`Exact/Homological/Diagram/Snake/Construct.lean`) constructs the connecting homomorphism $\delta$ computably from diagram data.
  - `Conjugate R M` now carries a `Module R` instance (`Exact/Ground/Algebra/Naturality/Conjugate/Module.lean`), enabling `IteratedConjugate R M := Conjugate R (Conjugate R M)` and `tauLinear_naturality`.

### 3. Restoring Tier I Ground Isolation & Clean Dependency Boundaries
- **What we found:** `Exact/Ground/Algebra/Naturality/Module/Bundled.lean` had imported `Exact.Category.Core`, violating Law 1 (Tier I Ground must have zero category-theory imports). In addition, `lakefile.lean` pulled in `aesop` alongside `batteries` and `plausible`, and global notation (`>>` in `ArrowOps.lean`, unscoped `-->` in `Quiver.lean`) leaked into downstream scopes.
- **Why we changed it:** Layer boundaries that exist only in prose inevitably erode. Similarly, `Exact/` must remain a pure, zero-dependency mathematical core (no Mathlib, no Batteries, no Plausible, no Aesop), while `Tests/` should freely leverage `Batteries` (linters) and `Plausible` (property-based testing and counterexample shrinking).
- **What we built:**
  - Moved `ModuleCat` out of `Exact/Ground/` into `Exact/Return/ModuleCat.lean` (alongside `ModuleCatAdd.lean` and `ModuleCatBiprod.lean`), where categorical re-derivation properly belongs under Meserve returnability.
  - Removed `aesop` completely from `lakefile.lean`, `lake-manifest.json`, and CI; kept `batteries` and `plausible` at `v4.36.0` strictly for `Tests/`.
  - Removed global `>>` and scoped `-->` inside `Exact.Quiver`.
  - Automated both isolation rules in `Tests/Audit/ModuleGraph.lean` using `env.allImportedModuleNames` (`738` Tier I transitive imports audited; `1,159` `Exact` core transitive imports audited).

### 4. Replacing Monolithic Automation (`aesop`) with Scoped Micro-Tactics
- **What we found:** Pulling in `aesop` contradicted the Phosphene principle of transparent, deterministic proof terms and bloated the dependency graph. Global `simp` sweeps similarly obscure normal forms and break unpredictably under refactoring.
- **Why we changed it:** Domain-specific proof steps in order theory, category theory, preadditive diagrams, and linear naturality have tiny, terminating normal forms. Deterministic `scoped` micro-tactics execute in microseconds, emit structured error codes (`PEA-ORDER-*`), avoid grammar collisions, and keep proof terms auditable.
- **What we built:** `Exact/Tactics/{Core,Order,Category,Algebra}.lean` providing `order_squeeze`, `order_trans`, `cat_assoc`, `preadd_zero`, and `eval_unfold`. Importantly, `Core.lean` and `Order.lean` import only `Lean.Elab.Tactic.Basic` (not full `import Lean`) so the core import graph stays lean. `Tests/Tactics/MicroTactics.lean` verifies positive behavior, `#guard_msgs` negative diagnostics, and the actual compiled kernel `Expr` (confirming `order_squeeze` invokes `Exact.Ground.Order.le_antisymm` directly).

### 5. Grounding Abstract Theorems in Executable Models & Counter-Models
- **What we found:** Without a rich, computable Abelian category model, all Tier VI homological theorems (kernels, cokernels, biproducts, pullbacks, pushouts, epi-monic factorizations, First Isomorphism Theorem, Short Five Lemma, Snake Lemma) remained untested at runtime.
- **Why we changed it:** In Kneebone and Hilbert's sense, an axiomatic theory requires both **positive realizations** (proving non-vacuity and exercising every computation) and **boundary counter-models** (proving that axioms are sharp and cannot be dropped).
- **What we built:**
  - `Exact/Model/` providing computable realizations across all tiers: `IntRing`, `ZMod`, `ZModField` (`IsPrimeMod 3/5/7`), `FinSpace` (characteristic-3 Footnote 2 sharpness witness `zmod3Bilinear`), and **`Exact/Model/FinVect/`** — a complete Gaussian-elimination proof of `IsAbelian (FinVect p)` for prime moduli $p$ (normal form $P \gg D_r \gg Q = A$, decidable matrix equality `DecidableEq`/`BEq`, kernels, cokernels, biproducts, and canonical projections).
  - `Tests/Models/CounterModels.lean` formally proving boundary sharpnesses: `empty_not_abelian`, `zmod4_no_positive_cone`, `zmod3_nonzero_invariant_bilinear`, `bowtie_no_join`, and `intDvd_not_antisymm`.

### 6. Replacing `grep` & Shell Scripts with a 5-Layer Native `lake test` Suite
- **What we found:** Earlier verification relied partly on shell wrappers (`scripts/verify.sh`) and ad-hoc checks, while `Tests/Reflection/` only checked typecheckability of a handful of declarations and `Plausible` property testing had been dropped.
- **Why we changed it:** `grep` is not a test criterion and a shell script is not a test suite. Structural invariants, semantic correctness, computational accuracy, and non-degeneracy must all be verified by **typed, compiled, executable Lean tests** run natively by `lake test`.
- **What we built:** A 5-layer verification harness in `Tests/Main.lean` (`@[test_driver]`) combining kernel audits, Batteries linters, `#guard` compute oracles, `Plausible` randomized property tests, `Plausible` negative counterexample falsification, and micro-tactic kernel `Expr` checks.

---

## II. Current Repository Architecture

```text
Exact/                                  # 100% standalone, 0 external deps, 0 noncomputable, all files <= 90 lines
├── Ground/                             # Tier I: Autonomous Ground (ZERO category imports; kernel-enforced)
│   ├── Order/                          #   Domain A: Base, Relation, Ordering, Lattice, Galois, Return, WellOrdered
│   └── Algebra/Naturality/             #   Domain C: Module, Conjugate (with Module R), Iterated, Evaluation, Obstruction
├── Syntax/                             # Tier IV: Reflective coordinates (Free quiver Path)
├── Category/                           # Tier III: Atomic Erlangen stratification (Quiver, ArrowOps, Laws, Op, Morphism)
├── Functor/                            # Tier V: Prefunctor, Functor, Natural, Preservation, Free, Universal
├── Homological/                        # Tier VI: Computable Homological Apex
│   ├── Zero/                           #   Computable Initial, Terminal, ZeroObject, ZeroMorphisms
│   ├── Preadditive/                    #   Preadditive enrichment, Bilinear, Difference, Group
│   ├── Equalizer/ & Kernel.lean        #   Kernels, Cokernels, Universal properties
│   ├── Biproduct/                      #   Orthogonal idempotents, Product/Coproduct, Universal
│   ├── Limit/                          #   Pullbacks (EpicDiff/Epic) & Pushouts (MonoDiff/Monic) wired to IsAbelian
│   ├── Abelian/                        #   Strong IsAbelian, isoOfMonoEpi, Factorization, FirstIso, KernelOfCokernelComp
│   ├── Sequence.lean                   #   IsExact & minimal ShortExactSequence
│   └── Diagram/                        #   Witness-preserving FiveLemma/Iso & computable Snake/{Roof,Floor,Construct}
├── Return/                             # Meserve Returnability (ModuleCat, ModuleCatAdd, ModuleCatBiprod)
├── Model/                              # Computable Realizations across all Tiers
│   ├── IntRing.lean                    #   Ordered CommRing on Int
│   ├── ZMod.lean & ZModField.lean      #   Modular rings, prime fields (p = 3, 5, 7), zmod4_no_positive_cone
│   ├── FinSpace.lean                   #   FinVec & char-3 Footnote 2 witness (zmod3Bilinear)
│   └── FinVect/                        #   Computable Gaussian-elimination Abelian category IsAbelian (FinVect p)
└── Tactics/                            # Deterministic scoped micro-tactics (Core, Order, Category, Algebra)

Tests/                                  # Native @[test_driver] suite (uses Batteries & Plausible)
├── Audit/                              # Layer 1: Hygiene, ModuleGraph, Axioms/Computability, Batteries Lint
├── Compute/                            # Layer 2: Executable #guard oracles (Order, Naturality, FinVect 5)
├── Properties/                         # Layer 3: Plausible Harness, Generators, Order/Category/Homological props & Falsification
├── Tactics/                            # Layer 4: MicroTactics positive tests, #guard_msgs diagnostics, kernel Expr check
├── Models/                             # Formal boundary & non-vacuity CounterModels
├── API/                                # Public API & reflection checks (ExactAPI.lean)
└── Main.lean                           # Unified `lake test` runner executing all 5 layers
```

---

## III. The 5-Layer Native Verification Architecture (`lake test`)

Every pull request and local run executes `lake build Exact Tests && lake test` under `-DwarningAsError=true`:

| Layer | Module(s) | What Is Enforced | Current Baseline |
| :--- | :--- | :--- | :--- |
| **Layer 1a: Hygiene** | `Tests/Audit/Hygiene.lean` | Valid UTF-8, zero forbidden control chars, every `.lean` file in `Exact/` strictly `≤ 90` lines | 183 files in `Exact`, 17 files in `Tests` |
| **Layer 1b: Module Graph** | `Tests/Audit/ModuleGraph.lean` | Kernel `env.allImportedModuleNames`: Tier I `Exact.Ground.*` has zero higher-tier imports; `Exact` has zero external deps (`Batteries`, `Plausible`, `Aesop`, `Mathlib`) | 738 Tier I imports, 1,159 core imports |
| **Layer 1c: Axioms & Computability** | `Tests/Audit/Axioms.lean` | `collectAxioms ⊆ {propext, Classical.choice, Quot.sound}` and `Lean.isNoncomputable = false` on every `Exact` declaration | 2,426 declarations, 0 forbidden, 0 noncomputable |
| **Layer 1d: Static Linters** | `Tests/Audit/Lint.lean` | Batteries `#lint-` (`impossibleInstance`, `nonClassInstance`, `simpNF`, `simpComm`, `checkType`, `synTaut`, `unusedHavesSuffices`) on `Exact` | All 7 linters clean at compile time |
| **Layer 2: Compute Oracles** | `Tests/Compute/*.lean` | Exhaustive `ZMod 3/5/7` field inverses, double-dual `tauLinear` commutation, char-3 Footnote 2 witness, and `FinVect 5` homological oracles (`computeNormalForm`, `epiMonicFactorization`, `coimage_iso_image`, non-diagonal `short_five_iso` inverse, nontrivial Snake `δ ≠ 0`) | 100% kernel-reduced `#guard` & runtime assertions |
| **Layer 3a: Plausible Properties** | `Tests/Properties/{Order,Category,Homological}Props.lean` | Randomized `Plausible` property tests over `Int`, `ZMod 5/7`, `Nat` divisibility, `Path`, and `FinVect 5` matrices (associativity, bilinearity, normal forms, kernels/cokernels, epi-monic factorization, pullbacks/pushouts, random `short_five_iso` matrix inverses) | 17 property suites (50–100 samples each) |
| **Layer 3b: Plausible Falsification** | `Tests/Properties/Falsification.lean` | Negative property tests asserting `Plausible` **actively finds counterexamples** to false strengthenings (`ZMod 4` domain, `FinVect 5` commutativity, char-3 `3a = 0 → a = 0`, rank additivity) | 4 active counterexamples verified |
| **Layer 4: Tactics & API** | `Tests/Tactics/MicroTactics.lean`, `Tests/Models/CounterModels.lean`, `Tests/API/ExactAPI.lean` | Positive tactic tests, `#guard_msgs` diagnostic checks (`PEA-ORDER-001..005`), kernel `Expr` head verification (`le_antisymm`), formal counter-models, public API checks | All verified at compile & run time |

---

## IV. Engineering Invariants for Contributors

When extending `phosphene/exact`, every contribution must preserve these invariants (automatically enforced by `lake build Exact Tests && lake test`):

1. **Zero external imports in `Exact/`.** Never import `Batteries`, `Plausible`, `Aesop`, or `Mathlib` from any file under `Exact/`.
2. **Tier I Ground purity.** Never import `Exact.Category`, `Exact.Functor`, `Exact.Homological`, `Exact.Return`, or `Exact.Syntax` from `Exact.Ground.*`. Categorical wrappers belong in `Exact/Return/`.
3. **100% computable core.** Never introduce `noncomputable` in `Exact/`. Return explicit witness-carrying data (`Iso`, subtypes, computable normal forms) so downstream models and oracles can execute theorems directly.
4. **Micro-module budget.** Keep every `.lean` file under `Exact/` strictly `≤ 90` lines.
5. **Scoped syntax & micro-tactics only.** Never declare global notations or global tactic macros in `Exact/`; scope them inside domain namespaces and import only `Lean.Elab.Tactic.Basic` for tactic elaborators.
6. **Test every new theorem executably.** Pair new abstract structures with a concrete realization in `Exact/Model/` (or `Exact/Return/`), a compute/Plausible test in `Tests/Compute/` or `Tests/Properties/`, and—where an axiom is sharp—a boundary counter-model or falsification test.
