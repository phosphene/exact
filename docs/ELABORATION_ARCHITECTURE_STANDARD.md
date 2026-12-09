# Strategic Specification: The Phosphene Elaboration Architecture (PEA)

> **Implementation Status (Updated Post-PR #44):** The PEA principles below—strict `scoped` syntax, zero global notation leakage, deterministic `O(1)` local-context dispatch, structured `PEA-*` error codes, `≤ 90`-line micro-modules, and kernel `Expr` verification—are implemented in `Exact/Tactics/` and enforced by `Tests/Tactics/MicroTactics.lean` and `Tests/Audit/`. See [Section V](#v-implementation-status--evolution) for how PEA was realized in `Exact/Tactics/`.

## Production-Grade Standards for Deterministic Micro-Elaboration and Scoped Syntax in Lean 4

### I. The Mandate: Zero Technical Debt in Metaprogramming

In traditional formal libraries, metaprogramming and typeclasses accumulate technical debt in three fatal ways:
1. **Ad-hoc Syntax Sprawl:** Random `syntax` declarations and unconstrained macro rules scattered across files without life-cycle management, causing grammar collisions and opaque parsing failures.
2. **Global Typeclass Drift:** Delegating semantic resolution to open-ended typeclass searches that silently slow compilation and fail unpredictably when downstream modules import conflicting instances.
3. **Implicit Coercion Spaghetti:** Coercions chained through runtime wrappers (`Coe`, `CoeFun`, `CoeSort`) that inject invisible terms, pollute goal states, and generate brittle defeq mismatches.

To achieve production-grade quality, the Phosphene platform rejects ad-hoc "hooks." Metaprogramming in `Exact` must be as rigorously specified, decomposed, and verified as our mathematical kernels.

We define the **Phosphene Elaboration Architecture (PEA)**: a self-sufficient, deterministic subsystem governing how syntax, elaboration, and term synthesis operate across all domains.

---

### II. Core Architectural Principles of PEA

```
                      ┌─────────────────────────────────────────┐
                      │            Layer 0: Grammar             │
                      │  Isolated Syntax Categories & Scopes    │
                      └────────────────────┬────────────────────┘
                                           │
                                           ▼
                      ┌─────────────────────────────────────────┐
                      │          Layer 1: Determinism           │
                      │  Direct Kernel Term Construction (Expr) │
                      │  (No backtracking, no global search)    │
                      └────────────────────┬────────────────────┘
                                           │
                                           ▼
                      ┌─────────────────────────────────────────┐
                      │          Layer 2: Local Scope           │
                      │  Explicit Scoped Namespaces & Modifiers │
                      │  (Zero leak into downstream modules)    │
                      └────────────────────┬────────────────────┘
                                           │
                                           ▼
                      ┌─────────────────────────────────────────┐
                      │         Layer 3: Verification           │
                      │  Compile-time #guard & Soundness Gates  │
                      └─────────────────────────────────────────┘
```

#### 1. The Rule of Strict Bounded Scope (`scoped` / `local`)
- No elaboration rule (`elab`, `elab_rules`), macro (`macro`, `macro_rules`), or notation may be declared globally in the root namespace.
- Every elaboration extension must be qualified with `scoped` inside a dedicated domain namespace (e.g., `namespace Exact.Ground.Algebra.Syntax`) or declared `local` to a single translation unit.
- Downstream modules import capabilities explicitly via `open scoped Exact.Ground.Algebra.Syntax`. When the scope is closed, the grammar returns cleanly to standard Lean 4.

#### 2. Deterministic Direct Elaboration (No Heuristic Backtracking)
- An elaborator must never rely on backtracking search over arbitrary expressions.
- Given an expected type or explicit head symbol, the elaborator must execute a **single deterministic pass**:
  1. Inspect head constructors/types via `Lean.Meta.whnf` or pattern matching.
  2. Reject invalid types immediately with informative, actionable diagnostic errors (`throwErrorAt`).
  3. Synthesize the exact primitive `Expr` projection or application directly.
- **Complexity Guarantee:** $O(1)$ dispatch time against the local context (`LocalContext`), zero global environment discrimination tree sweeps.

#### 3. Bounded Micro-Modules ($\le 90$ Lines)
- Just as with our mathematical theories, elaboration logic must be decomposed into micro-modules under a dedicated namespace `Exact.Elab.*`:
  - `Exact.Elab.Core`: Shared typing predicates, error reporting utilities, and expression builders.
  - `Exact.Elab.Algebra`: Scoped resolution for algebraic morphisms, scalar actions, and evaluation projections.
  - `Exact.Elab.Order`: Scoped resolution for poset inequalities and meet/join syntax.
  - `Exact.Elab.Category`: Scoped resolution for arrow compositions and hom-typing.

#### 4. Total Separation of Syntax, Semantics, and Verification
- **Syntax Definition:** Lives in `Exact.Elab.<Domain>.Syntax`.
- **Term Elaborator:** Lives in `Exact.Elab.<Domain>.Elab`.
- **Verification Suite:** Every elaborator must be paired with compile-time `#guard` tests in `Tests/Elab/<Domain>Tests.lean` asserting that the generated `Expr` matches the exact hand-written kernel term bit-for-bit.

---

### III. Specification: Canonical Scoped Patterns

#### Pattern 1: Morphism Projection (Bypassing `CoeFun`)
Instead of an open typeclass search for `CoeFun`, we define an explicit, deterministic projection elaborator:

```lean
namespace Exact.Elab.Algebra

open Lean Meta Elab Term

/-- Deterministic morphism application: `f ⬝ x` elaborates directly to `f.toFun x`
    for bundled homomorphisms, guaranteeing zero coercion overhead. -/
scoped syntax:max term:max " ⬝ " term:arg : term

scoped elab_rules : term
  | `($f ⬝ $x) => do
    let fExpr ← elabTerm f none
    let fType ← inferType fExpr
    let fTypeWhnf ← whnf fType
    -- Explicit structural dispatch against known bundled types
    if fTypeWhnf.isAppOfArity ``Exact.Ground.Algebra.LinearMap 3 then
      let xExpr ← elabTerm x none
      return mkApp2 (mkConst ``Exact.Ground.Algebra.LinearMap.toFun) fExpr xExpr
    else
      throwErrorAt f "PEA-001: Expected LinearMap, found type: {fType}"
```

#### Pattern 2: Canonical Instance Binding (Bypassing Open-Ended Typeclass Search)
When an expression requires a standard mathematical structure on a known carrier (such as $R$ viewed as a module over itself, or a product order):

```lean
namespace Exact.Elab.Algebra

/-- Explicitly binds the canonical regular module structure `R` over `R`
    without triggering open-ended class synthesis. -/
scoped syntax "canonical_module% " term : term

scoped elab_rules : term
  | `(canonical_module% $R) => do
    let rExpr ← elabTerm R none
    return mkApp (mkConst ``Exact.Ground.Algebra.Ring.toSelfModule) rExpr
```

---

### IV. Quality & Verification Gates for PEA (Gate Integration)

To satisfy production-grade quality standards, all elaboration and metaprogramming code must pass four verifiable gates:

1. **Gate 1 (Clean Code & Hygiene):**
   - Strictly $\le 90$ lines per file.
   - Zero compiler warnings (`-DwarningAsError=true`).
   - All error paths must use `throwErrorAt` with unique, documented diagnostic codes (`PEA-xxx`).
2. **Gate 2 (Term Transparency):**
   - The expanded `Expr` of an elaborated term must contain no hidden meta-variables, no unresolved coercions, and no nested typeclass synthetic loops.
3. **Gate 3 (Equational Reflection):**
   - Verified via `Tests/Elab/*` using `#guard` to ensure that `f ⬝ x` is defeq to `f.toFun x`.
4. **Gate 4 (Axiom Footprint):**
   - Metaprogramming must not introduce synthetic axioms; proof terms generated by tactics or elaborators must be strictly checked by Lean's kernel against foundational axioms.

---

### V. Implementation Status & Evolution

In PR #44 (the 5-phase Phosphene DfT refactoring), PEA was operationalized directly through **`Exact/Tactics/`** rather than creating a separate `Exact/Elab/` term-sugar layer first:

1. **Why Scoped Micro-Tactics Preceded Term-Level Syntax Sugar:**
   Empirical auditing showed that the urgent proof-engineering bottlenecks were removing `aesop`, scoping leaked global notations (`>>` removed from `ArrowOps.lean`, `-->` scoped in `Quiver.lean`), and providing deterministic local-context solvers (`order_squeeze`, `order_trans`) and fixed-lemma normalizers (`cat_assoc`, `preadd_zero`, `eval_unfold`). Deferring custom term-application sugar (`f ⬝ x`) avoids unnecessary grammar surface until downstream ergonomics concretely demand it.
2. **Implemented `PEA-*` Diagnostic Registry (`Exact/Tactics/Order.lean`):**
   - `PEA-ORDER-001`: `order_squeeze` expected an equality goal `a = b`.
   - `PEA-ORDER-002`: `order_squeeze` could not locate local hypothesis `a ≤ b`.
   - `PEA-ORDER-003`: `order_squeeze` could not locate local hypothesis `b ≤ a`.
   - `PEA-ORDER-004`: `order_trans` expected an inequality goal `a ≤ c`.
   - `PEA-ORDER-005`: `order_trans` found no local reflexivity or 2-step chain from `a` to `c`.
3. **Minimal Compiler Footprint:**
   `Exact/Tactics/Core.lean` and `Exact/Tactics/Order.lean` import only `Lean.Elab.Tactic.Basic` (never full `import Lean`), keeping `Exact`'s transitive module graph small and audited by `Tests/Audit/ModuleGraph.lean`.
4. **Verified by Native `lake test` (`Tests/Tactics/MicroTactics.lean`):**
   - Negative diagnostic regression tests via `#guard_msgs`.
   - Direct kernel `Expr` verification (`verifyOrderSqueezeKernelExpr`) asserting that `test_order_squeeze`'s compiled proof term directly applies `Exact.Ground.Order.le_antisymm`.
   - Micro-module budget (`≤ 90` lines) and strict computability (`0 noncomputable`) enforced by `Tests/Audit/Hygiene.lean` and `Tests/Audit/Axioms.lean`.
