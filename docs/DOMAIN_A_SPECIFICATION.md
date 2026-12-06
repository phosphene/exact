# Domain A Architectural Specification: From Order Base to Detached Relations and Returnable Order

## Phosphene Mathematical Foundation: Supporting Ground (`Exact.Ground.Order`)

### Preamble: Why We Modified the Initial Agent Design

In an earlier design pass for the supporting ground of Order Theory (`Exact.Ground.Order`), an architectural sketch was proposed with the following linear dependency chain:

```
Witness ---> Cone ---> Relation ---> Lattice ---> Galois
```

While that sketch correctly recognized that order theory must be built as a self-contained mathematical domain before ascending to category theory, a close examination through the methodological lens of G. T. Kneebone (`[SK52]`, `[Kn63]`), Bruce E. Meserve (`[Me55]`), and Garrett Birkhoff & Saunders Mac Lane (`[BM41]`, `[BM67]`) revealed **four semantic and module-design flaws** that required structural revision:

1. **Importing Proof-Theoretic Jargon or Premature Polarity into the Root (`Witness` / `Positivity` vs. `Base`):**
   Calling the ground level `Witness` (`HasAdditiveWitness`) imports computational/type-theoretic terminology (treating an existential proof $\exists k, b = a + k$ as a "witness") into classical algebra. Conversely, calling the root `Positivity` commits too early to additive/multiplicative polarity (a positive cone $P \subseteq R$ closed under $+$ and $\cdot$, presupposing zero and negative elements), whereas bare "predication" is too broad because an arbitrary unary subset $U \subseteq X$ carries no generative interaction with algebraic operations. Following standard mathematical usage (topological bases, filter bases), naming the root module **`Exact.Ground.Order.Base`**—with **`OrderSubbase`** (a raw unary subset prior to closure) and **`OrderBase`** (a distinguished subset $B \subseteq M$ closed under the primary binary operation that generates a binary comparison via $a \preceq b \iff \exists p \in B, b = a \star p$)—captures the exact structural role of the module without arithmetic baggage or type-theoretic jargon. `PositiveCone` then takes its proper place inside `Base` as the specialization to groups and rings with subtraction.

2. **Skipping Raw Binary Relations (`Relation` vs. `Ordering`):**
   The earlier design jumped directly from `Cone` to bundled structures (`StrictOrder`, `Preorder`, `Poset`). As Kneebone (`[SK52]`, p. 1) emphasizes, mathematics studies *networks of formal relations* detached by degrees from particular entities. Before a relation is an order, it is a **raw binary relation** $R : \alpha \to \alpha \to \text{Prop}$ equipped with relational operations—converse ($R^{\text{op}}$) and relational composition ($R \circ S$)—and independent atomic properties (`IsRefl`, `IsIrrefl`, `IsTrans`, `IsSymm`, `IsAsymm`, `IsAntisymm`, `IsTrichotomous`). Separating **`Relation`** (raw relational calculus) from **`Ordering`** (`Preorder`, `Poset`, `LinearOrder`) honors Kneebone's detachment by degrees.

3. **The Linear-Order Trap (Missing Non-Linear Concrete Realizations):**
   In the earlier design, every concrete realization in the lower modules came from $\mathbb{N}$ under addition and ordered rings—both of which satisfy **trichotomy** and are therefore *linear* (total) orders. If every concrete model is linear, we have not genuinely detached *partial* order (`Preorder` / `Poset`) from *total* order! Following Kneebone's Ring-abstraction rule (whole numbers placed alongside polynomials), we must place **additively generated linear order** ($\mathbb{N}, \le$) alongside **multiplicatively generated divisibility** ($\mathbb{N}, \mid$ and $\mathbb{Z}, \mid$) and **subset inclusion** ($\mathcal{P}(X), \subseteq$). Comparing divisibility on $\mathbb{N}$ (a distributive lattice where antisymmetry holds) with divisibility on $\mathbb{Z}$ (a genuine preorder where $a \mid b$ and $b \mid a$ yields $a = \pm b$, failing antisymmetry) provides an organic, mathematically rich boundary realization rather than a contrived two-element toy.

4. **Missing Internal Returnability (Meserve's Touchstone):**
   Following Meserve (`[Me55]`, Ch. 2), an ascent into a simpler, more symmetrical abstraction must be governed by the ability to **systematically restrict** the higher structure to **re-derive the lower domain**, while continually returning to the lower domain for support. In Domain A, this requires explicit return paths: restricting a `Preorder` by antisymmetry (or taking the poset quotient $P / {\sim}$) to re-derive `Poset`, restricting an ordered ring to $\{x \mid 0 < x\}$ to re-derive its `PositiveCone` (`OrderBase`), and specializing `GaloisConnection` to direct/inverse image maps $f[-] \dashv f^{-1}[-]$.

---

### I. Methodological Grounding in Primary Verbatim Texts

Every module boundary in `Exact.Ground.Order` is governed by three primary methodological commitments.

#### 1. Detachment of Relational Networks from Operational Matter (`[SK52]`)

Kneebone establishes that mathematical abstraction proceeds by gradually detaching formal relations from the material entities and operations in which they are first exhibited:

> "Mathematics, as conceived today, is fundamentally the study of structure. Thus, although arithmetic is ostensibly about numbers and geometry about points and lines, the real objects of study in these branches of mathematics are the relations which exist between numbers and between geometrical entities. As mathematics develops, so it becomes more abstract, until at last it is seen to be concerned with networks of formal relations only, and not with any particular sets of entities between which the relations hold. The process of abstraction whereby the formal structure is by degrees detached from the concrete systems in which it is exhibited is of so great importance to the understanding of the nature of mathematics as to justify closer examination of the manner in which it takes place."

In Domain A, this detachment unfolds in two explicit stages: first, binary comparison is generated *inside* algebra via an **`OrderBase`** (`Exact.Ground.Order.Base`); second, the binary relation itself is *detached* from addition and multiplication into a pure relational network (`Exact.Ground.Order.Relation` and `Exact.Ground.Order.Ordering`).

#### 2. Comparative Recognition Across Materially Distinct Realizations (`[SK52]`)

Kneebone demonstrates through the progression from whole numbers and polynomials to rings, fields, and groups that an abstract structure is only legitimately isolated when distinct material systems are shown to sustain the same formal laws:

> "When studying elementary algebra one soon becomes aware of the close analogy that exists between the algebra of polynomials and the arithmetic of whole numbers; and it is now easy to account for this analogy by pointing out that polynomials, as well as numbers, satisfy the 'laws of algebra'. This is tantamount to saying that the system of numbers and the system of polynomials have a common structure; and when once this fact is recognized it is a natural step to undertake the study of an abstract system whose nature is unspecified beyond the fact that it has this particular structure. Such a system is known in algebra as a ring."

Within Domain A, we apply this exact comparative move by placing **additive order on $\mathbb{N}$**, **divisibility on $\mathbb{N}$ and $\mathbb{Z}$**, **ordered rings**, and **subset inclusion on $\mathcal{P}(X)$** side-by-side—isolating the shared relational skeletons of `Preorder`, `Poset`, and `Lattice` across radically different mathematical materials.

#### 3. Returnability Through Systematic Restriction (`[Me55]`)

Bruce E. Meserve establishes that ascending to a more symmetrical abstraction is justified by the principal goal of systematically restricting that higher system to re-derive the lower structures from which it began:

> "After considering projective geometry as a deductive system and developing algebraic representations for projective transformations, we shall change our point of view and consider projective geometry as a study of properties that are invariant under projective transformations. Then the set of projective transformations under consideration will be restricted systematically to obtain the transformations of affine and euclidean geometries. Thus these geometries are special cases of projective geometry."

And:

> "Although we shall endeavor to give a survey of the fundamental properties of projective geometry, we shall find it necessary to omit completely many interesting theorems and merely to mention others, in order to have time to attain our principal goal, the development of euclidean plane geometry from projective geometry. This goal will provide a basis for selecting most of the topics that we shall consider."

---

### II. Revised Module Architecture for Domain A (`Exact.Ground.Order`)

Replacing the five-file sketch with a six-module dependency hierarchy cleanly separates **generating order bases**, **raw relational calculus**, **assembled orderings**, **duality and extrema**, **adjoint transposition**, and **internal returnability**:

```
Exact.Ground.Order.Base (OrderSubbase, OrderBase, PositiveCone generating binary comparison)
         │
         ▼
Exact.Ground.Order.Relation (Detached R : alpha -> alpha -> Prop, converse, composition, atoms)
         │
         ▼
Exact.Ground.Order.Ordering (Preorder, Poset, StrictOrder, LinearOrder, quotient P/~)
         │
         ▼
Exact.Ground.Order.Lattice (OrderDual P^op, IsMeet, IsJoin, N-divisibility & P(X) models)
         │
         ▼
Exact.Ground.Order.Galois (Monotone maps, Galois connections, closure/interior operators)
         │
         ▼
Exact.Ground.Order.Return (Systematic restriction: Poset from Preorder, Cone from Ring)
```

---

### III. Module-by-Module Semantic & Mathematical Specification

#### Module 1: `Exact.Ground.Order.Base` (Generating Substrate at the Root)

* **Genealogical Provenance:** Birkhoff & Mac Lane (`[BM41]`, Sec. 1.3, "Ordered Integral Domains"); Meserve (`[Me55]`, Ch. 1).
* **Semantic Role:** Establishes order prior to binary relations as a **generating unary subobject** ($B \subseteq M$) within an operational domain. Just as a topological basis generates open sets without yet being a topology, an `OrderBase` generates a binary comparison via operational translation ($b = a \star p$ for $p \in B$) or difference ($b - a \in B$), showing how algebraic closure laws on $B$ *induce* relational transitivity, irreflexivity, and asymmetry without postulating them.
* **Decomposed Structures:**
  1. `OrderSubbase (M : Type u)`:
     * Raw unary predicate `mem : M -> Prop` on a carrier prior to algebraic closure—capturing bare symmetry-breaking predication without assuming operational closure.
  2. `OrderBase (M : Type u) [Mul M]` (and additive counterpart `[Add M]`):
     * Distinguished subset `mem : M -> Prop` closed under the primary binary operation (`mul_closed : mem x -> mem y -> mem (x * y)`).
     * Induced strict transition: `lt_base B a b := Exists fun p => B.mem p /\ b = a * p`.
     * Induced weak transition: `le_base B a b := (b = a) \/ lt_base B a b`.
     * *Theorem (Base Closure Generates Transitivity):* If `B` is an `OrderBase` and the ambient operation is associative, `lt_base B` is transitive.
  3. `AdditiveCone (G : Type u) [AddGroup G]` vs. `PositiveCone (R : Type u) [Ring R]`:
     * Specializes `OrderBase` to groups and rings with subtraction (`a <_P b := P.mem (b - a)`), separating additive closure and trichotomy (`add_closed`, `zero_not_mem`, `neg_disjoint`, `trichotomy`) from multiplicative closure (`mul_closed : P.mem x -> P.mem y -> P.mem (x * y)`).
     * *Theorems (`[BM41]` Sec. 1.3):* Trichotomy implies irreflexivity and asymmetry; in a `PositiveCone` over a ring, every non-zero square lies in the base (`x != 0 -> P.mem (x * x)`), and `P.mem 1`.
* **Boundary Realizations & Obstructions:**
  * *Positive Realization 1 (Additive Base):* `(Nat, +)` with `B.mem k := k != 0`, recovering standard linear order on $\mathbb{N}$.
  * *Positive Realization 2 (Multiplicative Base):* `(Nat, *)` with `B.mem k := k != 0`, generating divisibility (`a | b`), a non-linear order!
  * *Boundary Obstruction 1 (Zero Divisors):* $\mathbb{Z} \times \mathbb{Z}$ admits an `AdditiveCone` (lexicographic), but fails `PositiveCone` as a ring because $(1, 0) \cdot (0, 1) = (0, 0)$.
  * *Boundary Obstruction 2 (Complex Numbers):* No ring with $i^2 = -1$ admits a `PositiveCone` (since $i^2$ and $1^2$ would both lie in $P$, forcing $0 = 1 + i^2 \in P$).

#### Module 2: `Exact.Ground.Order.Relation` (Detached Relational Network)

* **Genealogical Provenance:** Kneebone (`[SK52]`, Intro; `[Kn63]`, Ch. 7); Birkhoff & Mac Lane (`[BM67]`, Ch. I.3 & I.5).
* **Semantic Role:** Detaches the binary relation $R : \alpha \to \alpha \to \text{Prop}$ completely from addition, multiplication, and generating bases. Studies pure relational operations and atomic properties prior to any order axioms.
* **Decomposed Structures:**
  1. *Relational Operations:*
     * `Rel.converse (R : alpha -> alpha -> Prop) : alpha -> alpha -> Prop := fun x y => R y x`
     * `Rel.comp (R S : alpha -> alpha -> Prop) : alpha -> alpha -> Prop := fun x z => Exists fun y => R x y /\ S y z`
     * `Rel.sub (R S : alpha -> alpha -> Prop) : Prop := forall x y, R x y -> S x y`
  2. *Atomic Relational Typeclasses (`Prop`-valued):*
     * `IsRefl R : forall x, R x x` (equivalently `Rel.sub Eq R`)
     * `IsIrrefl R : forall x, Not (R x x)`
     * `IsTrans R : forall x y z, R x y -> R y z -> R x z` (equivalently `Rel.sub (Rel.comp R R) R`)
     * `IsSymm R : forall x y, R x y -> R y x` (equivalently `Rel.sub R (Rel.converse R)`)
     * `IsAsymm R : forall x y, R x y -> Not (R y x)`
     * `IsAntisymm R : forall x y, R x y -> R y x -> x = y`
     * `IsTrichotomous R : forall x y, R x y \/ x = y \/ R y x`
     * `IsTotal R : forall x y, R x y \/ R y x`
* **Boundary Theorems (Relational Deduction):**
  * `IsIrrefl R` and `IsTrans R` imply `IsAsymm R`.
  * `IsAsymm R` implies `IsIrrefl R` and `IsAntisymm R`.
  * Every atomic property is preserved under `Rel.converse` (establishing the relational seed of duality).

#### Module 3: `Exact.Ground.Order.Ordering` (Preorders, Posets, & Strict/Weak Bridges)

* **Genealogical Provenance:** Hausdorff (1914); Birkhoff & Mac Lane (`[BM41]`, Ch. XI.1); Meserve (`[Me55]`, Sec. 1-13).
* **Semantic Role:** Assembles detached relational atoms into classical order structures, establishes the exact correspondence between strict (`<`) and weak (`<=`) orders, and constructs the poset quotient of a preorder.
* **Decomposed Structures:**
  1. `StrictOrder (alpha : Type u) [LT alpha] : Prop` extends `IsIrrefl (.<.)`, `IsTrans (.<.)`.
  2. `StrictLinearOrder (alpha : Type u) [LT alpha] : Prop` extends `StrictOrder alpha`, `IsTrichotomous (.<.)`.
  3. `Preorder (alpha : Type u) [LE alpha] : Prop` extends `IsRefl (.<=.)`, `IsTrans (.<=.)`.
  4. `Poset (alpha : Type u) [LE alpha] : Prop` extends `Preorder alpha`, `IsAntisymm (.<=.)`.
  5. `LinearOrder (alpha : Type u) [LE alpha] : Prop` extends `Poset alpha`, `IsTotal (.<=.)`.
* **Bridges & Boundary Realizations:**
  * *Strict/Weak Bridges:* `Preorder.ofStrict` (`a <= b := a < b \/ a = b`) and `StrictOrder.ofPreorder` (`a < b := a <= b /\ Not (b <= a)`), proving round-trip equivalence on posets.
  * *Organic Boundary Realization (`Nat` vs. `Int` Divisibility):*
    * Divisibility on `Nat` (`a | b`) satisfies `Poset` (antisymmetric), yet fails `IsTotal` (non-linear: `Not (2 | 3)` and `Not (3 | 2)`).
    * Divisibility on `Int` (`a | b`) satisfies `Preorder`, yet **provably fails `IsAntisymm`** (`2 | -2` and `-2 | 2`, yet `2 != -2`).
  * *Mutual-Bound Equivalence & Poset Reflection:* In any `Preorder`, `x ~ y := x <= y /\ y <= x` is an equivalence relation (`Setoid`), and the quotient `P / (~)` canonically forms a `Poset` (`PosetReflection P`). Applying `PosetReflection` to `(Int, |)` recovers `(Nat, |)` up to associates!

#### Module 4: `Exact.Ground.Order.Lattice` (Order Duality & Universal Extrema)

* **Genealogical Provenance:** Birkhoff & Mac Lane (`[BM41]`, Ch. XI.2-4).
* **Semantic Role:** Introduces order-duality (`OrderDual`) and defines greatest lower bounds (meets) and least upper bounds (joins) purely via external universal characterization—preparing the exact template for categorical limits and colimits.
* **Decomposed Structures:**
  1. `OrderDual (P : Type u) : Type u := P`, reversing `x <= y` to `y <= x`, preserving `Preorder`, `Poset`, and `LinearOrder`.
  2. `IsMeet (P : Type u) [LE P] (a b m : P) : Prop := forall z, z <= m <-> (z <= a /\ z <= b)`.
  3. `IsJoin (P : Type u) [LE P] (a b j : P) : Prop := forall z, j <= z <-> (a <= z /\ b <= z)`.
  4. `Lattice (P : Type u) [Poset P]` equipped with `inf : P -> P -> P` (`IsMeet`) and `sup : P -> P -> P` (`IsJoin`).
* **Canonical Theorems & Materially Distinct Realizations:**
  * *Uniqueness Boundary:* In a `Preorder`, any two meets `m1, m2` of `a, b` satisfy `m1 <= m2 /\ m2 <= m1` (unique up to mutual bound); in a `Poset`, `m1 = m2` literally via antisymmetry.
  * *Duality Theorem:* `IsMeet P a b m <-> IsJoin (OrderDual P) a b m`.
  * *Three Materially Distinct Realizations of `Lattice`:*
    1. Any `LinearOrder` (`min` as meet, `max` as join).
    2. Divisibility on `Nat` (`Nat.gcd` as meet, `Nat.lcm` as join).
    3. Subset inclusion on `Set X` (`inter` as meet, `union` as join).

#### Module 5: `Exact.Ground.Order.Galois` (Monotone Mappings & Adjoint Transposition)

* **Genealogical Provenance:** Ore (1944); Birkhoff & Mac Lane (`[BM41]`, Ch. XI).
* **Semantic Role:** Develops order-preserving maps and adjoint pairs of monotone functions (`GaloisConnection`) strictly within order theory—establishing the complete algebraic mechanics of units, counits, triangle identities, and closure operators without morphism-equality coherence.
* **Decomposed Structures:**
  1. `IsMonotone {P Q : Type u} [LE P] [LE Q] (f : P -> Q) : Prop := forall x y, x <= y -> f x <= f y`.
  2. `GaloisConnection {P Q : Type u} [Preorder P] [Preorder Q] (f : P -> Q) (g : Q -> P) : Prop := forall x y, f x <= y <-> x <= g y`.
* **Canonical Theorems & Concrete Realization:**
  * *Unit & Counit:* `x <= g (f x)` and `f (g y) <= y`.
  * *Triangle Identities:* `f (g (f x)) <= f x` and `g y <= g (f (g y))` (becoming exact equalities in a `Poset`).
  * *Closure & Interior Operators:* `c := g . f` is extensive (`x <= c x`), monotone, and idempotent in a `Poset` (`c (c x) = c x`).
  * *Preservation of Bounds:* Left adjoints preserve all joins (`IsJoin`); right adjoints preserve all meets (`IsMeet`).
  * *Concrete Realization (Direct & Inverse Image):* For any function `phi : X -> Y`, `directImage phi : Set X -> Set Y` and `preImage phi : Set Y -> Set X` satisfy `GaloisConnection`, recovering the classical set-theoretic closure and kernel identities.

#### Module 6: `Exact.Ground.Order.Return` (Internal Returnability & Restriction Loops)

* **Genealogical Provenance:** Meserve (`[Me55]`, Ch. 2, systematic restriction).
* **Semantic Role:** Enforces Meserve's returnability discipline *within* Domain A before ascending to category theory—demonstrating how higher-level order structures systematically restrict back down to recover the lower operational structures:
  1. **Ring-to-Base Return:** Given an `OrderedRing` (a `Ring` with a compatible `StrictLinearOrder`), restricting to $\{x : R \mid 0 < x\}$ re-derives a `PositiveCone` (`OrderBase`) in `Base`, proving an exact round-trip correspondence between the generating order base (`Base`) and binary ring order (`Ordering`).
  2. **Preorder-to-Poset Return:** Systematic restriction via `IsAntisymm` (and quotient reflection `PosetReflection`) re-derives `Poset` from `Preorder`.
  3. **Galois-to-Closure Return:** Restricting a `GaloisConnection` to the image of `g` re-derives an order-isomorphism between closed elements of `P` and open elements of `Q`.

---

### IV. Preparation for the Ascent to Category Theory

When Domain A (`Exact.Ground.Order`) is completed alongside Domain B (`Exact.Ground.Words`), Domain C (`Exact.Ground.Linear`), and Domain D (`Exact.Ground.Factorization`), it fulfills its dual role in the Phosphene architecture:

1. **Genetic Support:** `Relation` supplies the truth-valued prototype for `Quiver`; `Preorder` supplies the thin realization of `Category`; `OrderDual` supplies the prototype for `Op`; `IsMeet`/`IsJoin` supply the prototype for categorical products and coproducts; and `GaloisConnection` supplies the prototype for `Adjunction`.
2. **Returnable Specialization:** Once `Category`, `Op`, `Limit`, and `Adjunction` are established in `Exact.Category`, systematically restricting categories to **thin (proof-irrelevant) hom-types** re-derives `Preorder`, `OrderDual`, `Lattice`, and `GaloisConnection` as special cases—completing Meserve's projective-to-Euclidean return loop.
