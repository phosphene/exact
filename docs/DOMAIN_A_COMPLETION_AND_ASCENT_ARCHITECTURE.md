# Domain A Completion & The Grounded Ascent to Category Theory

> **Historical Record & Post-PR #44 Status:** This document records the completion of Domain A at PR #21. Subsequent refactoring (PR #44) tightened the micro-module budget strictly to `≤ 90` lines across all 183 files in `Exact/` (enforced by `Tests/Audit/Hygiene.lean`), achieved 100% computability (`0 noncomputable` across 2,426 declarations), realized the decomposed categorical/homological ascent through `Exact/Category/`, `Exact/Functor/`, `Exact/Homological/`, `Exact/Return/`, and `Exact/Model/FinVect/`, and added `Plausible` property + falsification testing. See [`DESIGN_FOR_TESTABILITY_ARCHITECTURE.md`](DESIGN_FOR_TESTABILITY_ARCHITECTURE.md).

## Phosphene Exact Architecture Record: Synthesis of Order Grounding, Valuation Ideals, and Comparative Ascent

### Preamble: The Threshold of Grounded Category Theory

With the formalization, four-gate DFT verification, and merge of **PR #21** (`Exact.Ground.Order.Return`), **Domain A (`Exact.Ground.Order`) is 100% complete**. It spans 42 autonomous micro-modules and 6 root facades across 1,621 audited declarations, adhering strictly to the Phosphene decomposed micro-module standards (all files $\le 101$ lines, zero deep indentation pyramids $\ge 10$ spaces, and 100% foundational axiom footprint without `sorryAx`).

Before ascending into Tier III (`Exact.Category`), this document records the meta-mathematical synthesis established across our deep study of:
1. **Garrett Birkhoff & Saunders Mac Lane (1941),** *A Survey of Modern Algebra*, Chapters I, XI, and XV.
2. **Saunders Mac Lane (1936),** *"A Construction for Absolute Values in Polynomial Rings"*, *Transactions of the American Mathematical Society*, Vol. 39, pp. 363–395.
3. **Bruce E. Meserve (1953, 1955),** *Fundamental Concepts of Algebra* and *Fundamental Concepts of Geometry* (The Systematic Restriction & Returnability Principle).
4. **G. T. Kneebone (1963),** *Mathematical Logic and the Foundations of Set Theory* (The Dressing-Room Fallacy & The Ring-Move).

---

### I. Retrospective: What Domain A Has Accomplished

Domain A was not designed as an informal collection of order definitions, but as an autonomous, self-contained mathematical ground structured into six genealogical modules:

```
                              ┌────────────────────────────────────────────────────────┐
                              │                 Exact.Ground.Order.Base                │
                              │ (Meserve Monoids, CommRing, PositiveCone, Obstructions)│
                              └──────────────────────────┬─────────────────────────────┘
                                                         │
                                                         ▼
                              ┌────────────────────────────────────────────────────────┐
                              │               Exact.Ground.Order.Relation              │
                              │ (Detached Rel, Converse, Atoms, Stratum A/B Bridges)   │
                              └──────────────────────────┬─────────────────────────────┘
                                                         │
                                                         ▼
                              ┌────────────────────────────────────────────────────────┐
                              │               Exact.Ground.Order.Ordering              │
                              │ (Preorder, Poset, LinearOrder, Bridges, PosetReflection)│
                              └──────────────────────────┬─────────────────────────────┘
                                                         │
                                                         ▼
                              ┌────────────────────────────────────────────────────────┐
                              │                Exact.Ground.Order.Lattice              │
                              │ (OrderDual, IsMeet/IsJoin, Consistency, Realizations)   │
                              └──────────────────────────┬─────────────────────────────┘
                                                         │
                                                         ▼
                              ┌────────────────────────────────────────────────────────┐
                              │                Exact.Ground.Order.Galois               │
                              │ (IsGalois, IsAntitoneGalois, ClosureOp, Preservation)  │
                              └──────────────────────────┬─────────────────────────────┘
                                                         │
                                                         ▼
                              ┌────────────────────────────────────────────────────────┐
                              │                Exact.Ground.Order.Return               │
                              │ (Meserve Systematic Restriction & Mac Lane 1936 Cuts)  │
                              └────────────────────────────────────────────────────────┘
```

1. **Module 1 (`Base`):** Solved where order comes from algebraically before binary relations exist:
   - Meserve Track: Monoids without subtraction generating order from operational carriers (`a + c = b`).
   - Mac Lane Track: Rings with subtraction generating order from unary algebraic cones ($b - a \in P$).
   - Kneebone Obstruction: Proved that complex numbers $\mathbb{C}$ cannot be ordered due to $i^2 = -1$.
2. **Module 2 (`Relation`):** Detached relational networks from operational carriers:
   - Stratum A: Pure relational calculus over uninterpreted `Rel α` (converse involution, reflexivity, transitivity, antisymmetry, trichotomy).
   - Stratum B: Ring-compatibility bridges showing that base closure generates relational transitivity.
   - Independence Sentinel: Hilbertian `swappedLt` model proving Stratum A subsists detached from ring axioms.
3. **Module 3 (`Ordering`):** Assembled the weak and strict order hierarchies:
   - Bounded bridges: Strict-to-weak (`ofStrict`) and weak-to-strict (`ofWeak`) round-trip bijections.
   - Poset Reflection: Proved that mutual bounds $x \sim y \iff x \le y \land y \le x$ form a `Setoid`, and the quotient $P / \sim$ is a genuine `Poset`.
   - Comparative Models: Contrasted $(\mathbb{N}, \mid)$ (non-linear poset breaking totality) against $(\mathbb{Z}, \mid)$ (preorder failing antisymmetry due to $2 \mid -2$ and $-2 \mid 2$).
4. **Module 4 (`Lattice`):** Established order duality and universal extrema:
   - Involutive Order Duality Functor ($P \mapsto P^{\text{op}}$).
   - Universal Extrema: Defined `IsMeet` and `IsJoin` purely via external inequalities against test elements $z$, proving uniqueness up to $\sim$ in preorders and up to $=$ in posets via the antisymmetry squeeze.
   - The BM41 Consistency Principle: Proved $a \le b \iff a \wedge b = a \iff a \vee b = b$.
   - Three Realizations & Sentinel: $\min / \max$ on chains, $\gcd / \text{lcm}$ on $(\mathbb{N}, \mid)$, $\cap / \cup$ on powersets, and the Bowtie poset proving $\text{Poset} \not\implies \text{Lattice}$.
5. **Module 5 (`Galois`):** Reconciled concrete antitone history with covariant categorical ascent:
   - Proved the exact duality bridge: $\text{IsAntitoneGalois } f\ g \iff \text{IsGalois } (P) (Q^{\text{op}})$.
   - Adjoint unit $\eta : p \le u(l(p))$, counit $\varepsilon : l(u(q)) \le q$, and triangle squeeze identities $l(u(l(p))) = l(p)$ and $u(l(u(q))) = u(q)$.
   - Proved $c = u \circ l$ is a closure operator on posets.
   - Preservation: Left adjoints preserve joins, right adjoints preserve meets, antitone connections convert joins into meets.
   - Realizations: Direct/preimage adjunction on $(\alpha \to \text{Prop})$ with non-injective closure defect, and principal bounds adjunction.
6. **Module 6 (`Return`):** Closed the Meserve return loops:
   - Ring Return: Restricted `OrderedRing` to $\{x \mid 0 < x\}$ to recover `PositiveCone R`.
   - Poset Reflection: Universal factorization of monotone maps from preorders into posets through the quotient.
   - Galois Fixed Points: Exact order-isomorphism on closed elements.
   - Mac Lane 1936 Valuation Cuts: Valuation filter cuts $\mathfrak{a}_{\ge \gamma} = \{f \in R \mid \gamma \le v(f)\}$ returning order theory directly into commutative ring ideals.

---

### II. The Five Methodological Laws Applied to Category Theory

As we prepare for the ascent to `Exact.Category`, we enforce the Five Methodological Laws of the Phosphene program:

```
[TIER I: THE AUTONOMOUS GROUND]
  ├─ Domain A: Exact.Ground.Order    (Posets, meets/joins, Galois connections, closure)
  ├─ Domain B: Exact.Ground.Word     (Magmas, semigroups, monoids, free words X*, congruences)
  ├─ Domain C: Exact.Ground.Ring     (Rings, ideals, valuations, key polynomials)
  └─ Domain D: Exact.Ground.Type     (Cartesian pairing, sums, function currying)
         │  (Strict Rule: No category-theoretic language allowed in Tier I)
         ▼
[TIER II: THE DETACHMENT THRESHOLD (THE RING-MOVE)]
  └─ Exact.Detachment.MorphismLineage (Side-by-side comparative alignment)
         │
         ▼
[TIER III: THE GROUNDED CATEGORICAL ASCENT]
  └─ Exact.Category (Quivers, categories, functors, natural transformations, adjunctions, limits)
         │  (Strict Rule: Every categorical abstraction must possess a verified retraction)
         ▼
[TIER V: THE RETURN LOOPS (THE PROJECTIVE TOUCHSTONE)]
  ├─ Restrict Category to Thin Quivers     ──> Re-derive Domain A (Lattice Duality & Galois)
  ├─ Restrict Category to Single-Object   ──> Re-derive Domain B (Monoids & Presentations)
  ├─ Restrict Category to Valued Rings    ──> Re-derive Domain C (Mac Lane 1936 Valuation Ideals)
  └─ Restrict Universal Arrow to Type      ──> Re-derive Domain D (Universal Products & Currying)
```

#### 1. Law 1: Autonomous Ground
Category theory is not the starting point of mathematics; it is its synthesis. `Exact.Category` must never be formalized in a vacuum. It must ascend out of ground domains where mathematicians calculated for centuries before Eilenberg and Mac Lane (1945).

#### 2. Law 2: The Ring-Move & Comparative Recognition
We isolate the categorical definitions by observing the shared morphic skeleton across divergent concrete materials:
- **Transitivity in Posets:** $x \le y \land y \le z \implies x \le z$ (Domain A).
- **Concatenation in Free Words:** $u \cdot (v \cdot w) = (u \cdot v) \cdot w$ (Domain B).
- **Divisibility in Rings:** $a \mid b \land b \mid c \implies a \mid c$ (Domain C / Mac Lane 1936).
- **Function Composition in Sets:** $(g \circ f)(x) = g(f(x))$ (Domain D).

#### 3. Law 3: Atomic Erlangen Stratification
We stratify categorical concepts by unbundling data from properties:
- `Quiver`: Raw directed graph data ($X \to Y : \text{Type } v$).
- `HasId` and `HasComp`: Operational assignments ($\text{id}_X$, $g \circ f$).
- `IsAssociative`, `IsLeftUnital`, `IsRightUnital`: Unbundled equational properties.
- `Category`: The full Erlangen invariant bundling these atomic strata.

#### 4. Law 4: Proof-Relevance over Truth-Values
A category is the **proof-relevant promotion** of a preorder:
$$\text{Rel } \alpha : \alpha \to \alpha \to \text{Prop} \quad \xrightarrow{\quad \text{Proof-Relevance} \quad} \quad \text{Quiver } \text{obj} : \text{obj} \to \text{obj} \to \text{Type } v$$
In a preorder, any two arrows between $x$ and $y$ are propositionally equal by proof irrelevance. In a category, there may be multiple distinct arrows (parallel paths, distinct words, different homomorphisms), requiring explicit natural isomorphisms rather than mere equalities.

#### 5. Law 5: The Projective Touchstone (Returnability)
Every categorical concept must possess an explicit retraction into the ground:
- `Category` restricted to thin quivers ($\forall X Y, \text{Subsingleton } (X \longrightarrow Y)$) must deductively re-derive `Preorder` and `Poset`.
- `Op` restricted to thin quivers must re-derive `OrderDual`.
- Categorical `Product` and `Coproduct` restricted to thin quivers must re-derive `IsMeet` and `IsJoin`.
- Categorical `Adjunction` ($F \dashv G$) restricted to thin quivers must re-derive `IsGalois` ($l \dashv u$).

---

### III. The Mac Lane 1936 Grounding: The Arithmetic Frontier of Category Theory

Saunders Mac Lane’s 1936 *TAMS* paper (*"A Construction for Absolute Values in Polynomial Rings"*) serves as our concrete algebraic anchor for Tier I/III interaction:

1. **Finite Key Polynomial Augmentation vs. Transfinite Limit Valuations ($V_\infty$):**
   - Finite inductive valuations $V_n = [V_0, V_1(\phi_1) = \mu_1, \dots, V_n(\phi_n) = \mu_n]$ capture discrete algebraic extensions (ramified vs. unramified), producing finitary closures.
   - Limit valuations $V_\infty(f) = \sup_{i \ge 0} V_i(f)$ demonstrate the existence of infinite chains of key polynomials approximating pseudo-roots, where every individual polynomial stabilizes at a finite stage $N(f)$, yet $\sup_f N(f) = \infty$.
   - This provides the concrete mathematical necessity for **filtered colimits** and **directed suprema**, grounding abstract limit theory in the arithmetic of polynomial rings.
2. **The Ideal-to-Filter Antitone Galois Adjunction:**
   - Every valuation $V$ on $K[x]$ defines an antitone Galois connection between the lattice of ideals $\mathfrak{a} \subseteq K[x]$ and the lattice of upward-closed value cuts $\gamma \in \Gamma \cup \{\infty\}$.
   - The valuation ideal $\mathfrak{a}_{\ge \gamma} = \{f \in K[x] \mid \gamma \le V(f)\}$ is the exact closure operator $c_V(\mathfrak{a})$ measuring algebraic defect.
   - When we test categorical adjunctions and Kan extensions in Tier III, this correspondence provides our primary non-trivial verification benchmark.

---

### IV. Roadmap for Future Work

Now that Domain A is closed and documented, the roadmap for the next development cycles is clearly delineated:

1. **Phase 1: Domain B Formalization (`Exact.Ground.Word`):**
   Formalize the second Tier I autonomous ground pillar:
   - Magmas, Semigroups, Monoids, Free Words $X^*$.
   - Word concatenation, associativity, and presentation congruences.
   - Reversible / involutive monoids (the linguistic prototype of dagger categories and groupoids).
2. **Phase 2: Comparative Detachment (`Exact.Detachment.MorphismLineage`):**
   Place Domain A (`Order`), Domain B (`Word`), and `Base.Ring` side-by-side to formalize the proof-relevant promotion into quivers.
3. **Phase 3: Decomposed Categorical Ascent (`Exact.Category`):**
   Decompose `Exact/Category/Core.lean` and `Morphism.lean` into autonomous micro-modules ($\le 90$ lines):
   - `Category/Quiver.lean`, `Category/Composition.lean`, `Category/Associativity.lean`, `Category/Unitality.lean`.
   - `Category/Dual.lean` (`Op` matching `OrderDual`).
   - `Category/Functor.lean`, `Category/Natural.lean`, `Category/Adjunction.lean`.
4. **Phase 4: Returnability Suite (`Exact.Category.Return`):**
   Formalize the explicit retraction theorems:
   - `Category.Return.Thin`: Retraction of categories and adjunctions to posets and Galois connections.
   - `Category.Return.Monoid`: Retraction of single-object categories to monoids.
   - `Category.Return.Valuation`: Retraction of adjunctions to Mac Lane 1936 valuation ideals.
