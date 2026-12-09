# Strategic Architecture: Grounded Naturality, Micro-Modular Deconstruction, and Domain-Specific MetaM Tactics

> **Implementation Status (Updated Post-PR #44):** Both `Exact.Ground.Algebra.Naturality` and `Exact.Tactics` are now implemented, strictly `scoped`, 100% computable, and verified by the native 5-layer `lake test` suite. See [Section IV](#iv-implemented-architecture--evolution-from-initial-sketch) and [`DESIGN_FOR_TESTABILITY_ARCHITECTURE.md`](DESIGN_FOR_TESTABILITY_ARCHITECTURE.md) for the exact implemented layout and reasons for design refinements.

## Phosphene Exact Architectural Blueprint: Post-Domain-A Redesign

### I. The Methodological Provocation

Following the completion and merge of **Domain A (`Exact.Ground.Order`)**, the close reading of **Eilenberg & Mac Lane (1945)**, and the architectural directive from Ed Phil, the Phosphene program enters a fundamental redesign.

This redesign rejects two dominant pathologies of the contemporary formal mathematics ecosystem:
1. **The Monolithic Library Pathology (Mathlib Syndrome):**
   Massive, tangled inheritance hierarchies where hundreds of typeclasses and monolithic files choke compilation, hide computational meaning, erase mathematical genealogy, and obscure the boundaries between autonomous domains.
2. **The Monolithic Tactic Pathology (`aesop`, `simp` sledgehammers):**
   Opaque, heavy-duty heuristic search engines running uncontrolled backtracks and global lemma sweeps. These sledgehammers blow through memory, produce fragile non-deterministic proofs, introduce hidden dependencies, and decouple the proof state from the mathematical normal forms of the domain.

Against these two pathologies, the Phosphene platform establishes an autonomous, verified software architecture:
- **Modular Architecture:** Micro-modules ($\le 90$ lines, zero deep indentation pyramids $\ge 10$ spaces, strictly foundational axiom footprint).
- **Tactic Architecture:** **Domain-Specific Micro-Elaborations and Micro-MetaM Routines** running strictly on local environment tags, deterministic normal forms, and bounded term transformations.

---

### II. Grounding Naturality in Elementary Algebra (The Pre-Categorical Anchor)

Naturality was not conceived in 1945 as an abstract 2-categorical diagram, but as an inescapable algebraic necessity. Before introducing `Exact.Category`, we construct its algebraic prototype: `Exact.Ground.Algebra.Naturality`.

```
Exact.Ground.Algebra.Naturality
  ├── Module.lean      -- Minimal R-modules & linear maps (Hom_R(M, N))
  ├── Dual.lean        -- Linear functionals M* = Hom_R(M, R) & transpose f*
  ├── DoubleDual.lean  -- Canonical evaluation ev_M : M → M** & Commutation Theorem
  └── Obstruction.lean -- Mac Lane 1945 Footnote 2: Bilinear Obstruction for M ≅ M*
```

#### 1. The Positive Realization (`DoubleDual.lean`)
Let $R$ be our minimal `CommRing` (`Exact.Ground.Order.Base.Ring`). For linear map $f : M \to N$:
- Linear dual: $M^* := \text{LinearMap } R\ M\ R$.
- Transpose: $f^*(\psi)(m) := \psi(f(m))$.
- Double transpose: $f^{**}(\Phi)(\psi) := \Phi(f^*(\psi))$.
- Evaluation: $\text{ev}_M(m)(\phi) := \phi(m)$.

**The Fundamental Commutation Theorem:**
$$\text{ev}_N \circ f = f^{**} \circ \text{ev}_M$$
*Algebraic Proof:* For any $m \in M$ and $\psi \in N^*$:
$$f^{**}(\text{ev}_M(m))(\psi) = \text{ev}_M(m)(f^*(\psi)) = f^*(\psi)(m) = \psi(f(m)) = \text{ev}_N(f(m))(\psi)$$
This holds purely by equational unwinding, requiring zero categorical axioms.

#### 2. The Negative Realization: Mac Lane's Footnote 2 (`Obstruction.lean`)
Why is there no natural isomorphism $\sigma_M : M \to M^*$?
- Naturality under nonsingular endomorphisms $\lambda : M \to M$ requires:
  $$\sigma_M = \lambda^* \circ \sigma_M \circ \lambda$$
- Defining the bilinear form $B(x, y) := \sigma_M(x)(y)$ forces invariance under all $\lambda \in \text{GL}(M)$:
  $$B(x, y) = B(\lambda x, \lambda y)$$
- Setting $\lambda = 2 \cdot \text{id}_M$:
  $$B(x, y) = B(2x, 2y) = 4 B(x, y) \implies 3 B(x, y) = 0$$
- In any domain where $3$ is not a zero-divisor (e.g. fields of characteristic $\ne 3$), this forces $B(x, y) = 0$ for all $x, y$, proving that $\sigma_M$ cannot be an isomorphism.

---

### III. The Tactic Revolution: Domain-Specific Micro-MetaM Routines

We abandon monolithic automation in favor of lightweight, verified `MetaM` primitives designed specifically for our local environment.

#### 1. Flaws of Monolithic Tactics
- **Monolithic `simp` / `aesop`:**
  Maintains massive rule databases. Searching hundreds of irrelevant lemmas causes slow elaboration and unpredictable regressions when lemmas change.
- **Fragile Inductive Automation:**
  Generic automation does not know the *canonical normal forms* of our mathematical domains (e.g. ring polynomial form, poset squeeze, word canonical form).

#### 2. Principles of Phosphene Micro-MetaM Tactics
1. **Zero Global Lemma Sweeps:**
   A tactic must never scan the global Lean environment. It operates exclusively on:
   - Hypotheses currently in local scope (`getLCtx`).
   - Explicitly registered domain tags (`@[exact_order]`, `@[exact_word]`, `@[exact_ring]`).
2. **Deterministic Rewriting to Domain Normal Forms:**
   Instead of heuristic search, a micro-tactic implements a terminating, deterministic term-rewriter targeting a verified normal form:
   - `order_squeeze`: Solves $x = y$ when $x \le y$ and $y \le x$ are present in the context via antisymmetry.
   - `trans_chain`: Solves $x \le z$ by forward-chaining through existing relational paths.
   - `eval_comm`: Rewrites evaluation applications $\text{ev}(m)(\phi)$ to $\phi(m)$ and unfolds double dual compositions.
3. **Micro-Elaborators:**
   Syntax sugar and notation must elaborate directly to primitive Lean kernel terms without generating bloated auxiliary lemmas or intermediate subgoals.

#### 3. Architectural Blueprint for Micro-MetaM in `Exact`

We introduce a dedicated subsystem under `Exact/Tactics/`:

```
Exact/Tactics/
  ├── Core.lean        -- MetaM utilities: local context filters, tagged decl lookups
  ├── Order.lean       -- `order_squeeze`, `order_trans`, `chain_le`
  ├── Algebra.lean     -- `eval_unfold`, `linear_comm`
  └── Word.lean        -- `assoc_norm`, `word_canon`
```

##### Example: The `order_squeeze` Micro-MetaM Tactic
```lean
-- Conceptual implementation pattern
open Lean Meta Elab Tactic

/-- Solves `a = b` by finding `a ≤ b` and `b ≤ a` in the local context and applying `le_antisymm`. -/
elab "order_squeeze" : tactic => withMainGoal fun goal => do
  goal.checkNotAssigned `order_squeeze
  let target ← goal.getType'
  -- Match target of form `a = b`
  match target.eq? with
  | some (_, a, b) =>
    let lctx ← getLCtx
    -- Find `h1 : a ≤ b` and `h2 : b ≤ a` in local context
    let mut h1Opt : Option Expr := none
    let mut h2Opt : Option Expr := none
    for ldecl in lctx do
      if ldecl.isImplementationDetail then continue
      let t ← instantiateMVars ldecl.type
      -- Match on local relations...
      -- Build proof term: `mkAppN (mkConst ``Poset.le_antisymm) #[..., a, b, h1, h2]`
    -- Assign and return
  | none => throwError "order_squeeze expects an equality goal"
```

Benefits:
- **Execution Time:** Single-digit microseconds (no backtracking, no index lookups).
- **Transparency:** Produces a direct, minimal proof term for the Lean kernel.
- **Robustness:** Cannot be broken by downstream lemmas or universe changes.

---

### IV. Implemented Architecture & Evolution from Initial Sketch

Following the Phosphene DfT refactoring (PR #44), the conceptual blueprint above was refined and implemented across three verified subsystems:

1. **Grounded Naturality (`Exact/Ground/Algebra/Naturality/`) — Zero Category Imports:**
   - Implemented as micro-modules (`≤ 90` lines each): `Module/{Core,LinearMap,Self,Zero}.lean`, `Conjugate/{Core,Module,Iterated,Evaluation}.lean`, and `Obstruction/{Bilinear,Footnote2}.lean`.
   - **Why we upgraded `Conjugate` with `Module R` (`Conjugate/Module.lean`):** The initial sketch treated `M**` informally; equipping `Conjugate R M` with a genuine `Module R` instance makes `IteratedConjugate R M := Conjugate R (Conjugate R M)` an actual double-dual module, enabling linear `tauLinear` and `tauLinear_naturality`.
   - **Why `ModuleCat` moved out of Tier I (`Exact/Return/ModuleCat*.lean`):** Bundling `ModuleCat` inside `Exact/Ground/` previously leaked an import of `Exact.Category.Core` into Tier I. Moving `ModuleCat`, `ModuleCatAdd`, and `ModuleCatBiprod` to `Exact/Return/` restored strict Tier I isolation (kernel-verified by `Tests/Audit/ModuleGraph.lean`).
   - **Sharpness witness (`Exact/Model/FinSpace.lean`):** Verified computationally in `Tests/Compute/NaturalityCompute.lean` and formally in `Tests/Models/CounterModels.lean` (`zmod3_nonzero_invariant_bilinear`), showing why Footnote 2 requires $\operatorname{char} \ne 3$.

2. **Scoped Micro-Tactics (`Exact/Tactics/`) — Replacing `aesop` Completely:**
   - Implemented in four bounded modules:
     - `Exact/Tactics/Core.lean`: Local-context helpers (`getUserLocalHyps`, `matchEq?`, `matchLe?`).
     - `Exact/Tactics/Order.lean`: `scoped` `order_squeeze` and `order_trans` with structured `PEA-ORDER-001` through `PEA-ORDER-005` diagnostics.
     - `Exact/Tactics/Category.lean`: `scoped` `cat_assoc` and `preadd_zero` using fixed, finite `simp only [...]` normalizer lists (zero global `simp` sweeps).
     - `Exact/Tactics/Algebra.lean`: `scoped` `eval_unfold` normalizing `LinearMap` and double-dual `tauLinear` equations by extensionality + `rfl`.
   - **Why `Core.lean` & `Order.lean` import `Lean.Elab.Tactic.Basic` (not `import Lean`):** Importing the monolithic `Lean` root pulls ~1,700 compiler modules into `Exact`'s transitive import graph. Restricting to `Lean.Elab.Tactic.Basic` keeps `Exact` lightweight and auditable.
   - **Why `order_squeeze` uses `withMainContext` + `instantiateMVars` (not `withMainGoal` + `getType'`):** `getType'` and eager `whnfR` unfold `LE.le` before pattern-matching. Checking `isAppOfArity ``LE.le 4` before `whnfR` preserves the exact order relation head and emits direct `Exact.Ground.Order.le_antisymm` proof terms.

3. **Kernel-Level Tactic Verification (`Tests/Tactics/MicroTactics.lean`):**
   - Verifies positive execution of all 5 micro-tactics, negative `#guard_msgs` diagnostic tests (`PEA-ORDER-001..005`), and runtime kernel `Expr` inspection (`verifyOrderSqueezeKernelExpr` via `cinfo.value? (allowOpaque := true)`) confirming that `order_squeeze` compiles directly to `Exact.Ground.Order.le_antisymm` with zero search debris.
