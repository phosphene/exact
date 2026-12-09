# The 1945 Genesis of Naturality: Primary Reading, Foundational Tensions, and the Grounded Architecture of `Exact`

> **Implementation Note (Post-PR #44):** The grounded naturality program derived below is implemented in `Exact/Ground/Algebra/Naturality/` (including a full `Module R` instance on `Conjugate R M`, `IteratedConjugate R M`, `tauLinear_naturality`, and Footnote 2 bilinear obstructions) with zero category-theory imports (kernel-enforced by `Tests/Audit/ModuleGraph.lean`). Its characteristic-3 sharpness boundary is realized computably in `Exact/Model/FinSpace.lean` (`zmod3Bilinear`), verified in `Tests/Compute/NaturalityCompute.lean`, and proved in `Tests/Models/CounterModels.lean`. Categorical bundling lives separately in `Exact/Return/ModuleCat*.lean`, and scoped micro-tactics (`eval_unfold`, `order_squeeze`, etc.) live in `Exact/Tactics/`. See [`DESIGN_FOR_TESTABILITY_ARCHITECTURE.md`](DESIGN_FOR_TESTABILITY_ARCHITECTURE.md).

## Close Reading of Samuel Eilenberg & Saunders Mac Lane (1945), *"General Theory of Natural Equivalences"*

---

### Preamble: Methodological Stance and Historical Correction

In modern textbooks (from Mac Lane's own *Categories for the Working Mathematician* [1971] down to contemporary HoTT and Mathlib), category theory is presented in an inverted pedagogical order:
$$\text{Category} \quad \longrightarrow \quad \text{Functor} \quad \longrightarrow \quad \text{Natural Transformation}$$
This presentation obscures the genesis of the discipline. When Samuel Eilenberg and Saunders Mac Lane presented *"General Theory of Natural Equivalences"* to the American Mathematical Society on September 8, 1942 (published in *Transactions of the AMS*, Vol. 58, No. 2, September 1945, pp. 231–294), their discovery proceeded in the **exact opposite order**:
$$\text{Natural Transformation} \quad \longrightarrow \quad \text{Functor} \quad \longrightarrow \quad \text{Category}$$

As Mac Lane famously remarked in retrospect: **categories were not invented to study categories; they were invented to define functors, and functors were invented to define natural transformations.**

Furthermore, Eilenberg and Mac Lane did not conceive `[EM45]` as an abstract foundation to replace Zermelo-Fraenkel set theory. They were resolving concrete, practical mathematical obstructions where **classical element-wise or object-wise isomorphisms broke down under simultaneous transformation and passage to limits**.

This document carries out a line-by-line close reading of the primary 1945 text, systematically extracting its verbatim tensions, identifying its foundational collisions, and establishing how our supporting ground in `Exact` must be designed to sustain naturality from a genuine mathematical basis.

---

### I. The Primary Tensions in `[EM45]`: A Detailed Textual Analysis

#### 1. The Concrete Collision: The Coordinate-Free Double Dual vs. The Basis-Dependent Dual (Intro, pp. 231–234)

Eilenberg and Mac Lane open the paper not with an abstract definition, but with an elementary dilemma from finite-dimensional linear algebra.

Let $L$ be a finite-dimensional real vector space, and let $T(L) = \text{Hom}(L, \mathbb{R})$ be its dual (or "conjugate") space. Because $\dim L = \dim T(L)$, $L$ and $T(L)$ are isomorphic. But, as they observe on page 232:
> *"Such an isomorphism cannot be exhibited until one chooses a definite set of basis vectors for $L$, and furthermore the isomorphism which results will differ for different choices of this basis. For the iterated conjugate space $T(T(L))$, on the other hand, it is well known that one can exhibit an isomorphism between $L$ and $T(T(L))$ without using any special basis in $L$. This exhibition of the isomorphism $L \cong T(T(L))$ is 'natural' in that it is given simultaneously for all finite-dimensional vector spaces $L$."*

##### The Algebraic Anatomy of Simultaneity
To analyze this "simultaneity," they consider two vector spaces $L_1, L_2$ and a linear transformation $\lambda : L_1 \to L_2$.
1. $\lambda$ induces an assignment on functionals $t_2 \in T(L_2)$ via pre-composition:
   $$T(\lambda)(t_2) := t_2 \circ \lambda \qquad (T(\lambda) : T(L_2) \to T(L_1))$$
   Note that $T(\lambda)$ **reverses the direction of mapping**. It is **contravariant**, with $T(\lambda_2 \lambda_1) = T(\lambda_1) T(\lambda_2)$.
2. Iterating the conjugate reverses the direction a second time:
   $$T^2(\lambda) : T^2(L_1) \longrightarrow T^2(L_2)$$
   restoring **covariance**: $T^2(\lambda_2 \lambda_1) = T^2(\lambda_2) T^2(\lambda_1)$.
3. The evaluation map $\tau(L) : L \to T^2(L)$, defined by $[[\tau(L)]x]t = t(x)$, satisfies the **simultaneity equation** (eq. 3, p. 233):
   $$\tau(L_2) \circ \lambda = T^2(\lambda) \circ \tau(L_1)$$
   The two possible paths from $L_1$ to $T^2(L_2)$ in the square:
   $$\begin{array}{ccc}
   L_1 & \xrightarrow{\quad \lambda \quad} & L_2 \\
   \Big\downarrow \tau(L_1) & & \Big\downarrow \tau(L_2) \\
   T^2(L_1) & \xrightarrow{\quad T^2(\lambda) \quad} & T^2(L_2)
   \end{array}$$
   are identical.

##### The Negative Obstruction: Why $L \cong T(L)$ Cannot Be Natural (Footnote 2, p. 234)
Could one define a "natural" isomorphism $\sigma(L) : L \to T(L)$?
Attempting to force naturality on a single space $L_1 = L_2 = L$ requires:
$$\sigma = T(\lambda) \circ \sigma \circ \lambda$$
for every non-singular linear transformation $\lambda \in \text{GL}(L)$. In **Footnote 2 (p. 234)**, they provide the sharp, coordinate-free refutation:
> *"For suppose $\sigma$ had this property. Then $(x, y) = [\sigma(x)]y$ is a nonsingular bilinear form (not necessarily symmetric) in the vectors $x, y$ of $L$, and we would have, for every $\lambda$,
> $$(x, y) = [\sigma(x)](y) = [T(\lambda)\sigma\lambda x]y = [\sigma\lambda x]\lambda y = (\lambda x, \lambda y),$$
> so that the bilinear form is left invariant by every nonsingular linear transformation $\lambda$. This is clearly impossible."*

Testing this on scalar homotheties $\lambda = c \cdot \text{id}_L$ gives:
$$(x, y) = (c x, c y) = c^2 (x, y)$$
In any field with an element $c$ such that $c^2 \ne 1$ (e.g. $c = 2$ in characteristic $\ne 2, 3$), this forces $(x, y) = 0$ for all $x, y$, destroying nonsingularity!
**Naturality is thus revealed as an exact algebraic invariant that measures the absence of arbitrary choices.**

---

#### 2. The Historical Spark: Admissibility of Limits in Homology (Intro, p. 236 fn. 4; Ch. IV, pp. 272–283)

Why did Eilenberg and Mac Lane care about isolating this condition?
They disclose the immediate historical origin in Footnote 4 (p. 236):
> *"Such limiting processes are essential in the transition from the homology theory of complexes to that of spaces. Indeed, the general theory developed here occurred to the authors as a result of the study of the admissibility of such a passage in a relatively involved theorem in homology theory (Eilenberg and Mac Lane, Group extensions and homology, Ann. of Math. vol. 43 (1942) pp. 757–831, especially, p. 777 and p. 815)."*

In Čech homology, spaces are approximated by nerve complexes of open coverings ordered by refinement:
$$\check{H}_q(X) = \varinjlim_{\alpha} H_q(K(U_\alpha))$$
If one establishes an isomorphism between homology groups of complexes at each finite stage:
$$\theta_\alpha : H_q(K_\alpha) \xrightarrow{\quad \cong \quad} G_\alpha$$
one cannot assert that the limit groups are isomorphic:
$$\varinjlim H_q(K_\alpha) \cong \varinjlim G_\alpha$$
**unless the isomorphisms $\theta_\alpha$ commute with the bonding projections $\pi_{\beta\alpha}$**:
$$\theta_\beta \circ \pi_{\beta\alpha} = \pi'_{\beta\alpha} \circ \theta_\alpha$$
Naturality is the exact **integrability condition** enabling an isomorphism to pass to the limit. Without it, the limit map does not even exist.

---

#### 3. The Secondary Role of Objects and the Auxiliary Nature of Categories (§1, §3, & §6, pp. 237–247)

How did Eilenberg and Mac Lane view the concept of a "Category"?
Their statements stand in radical opposition to modern categorical foundationalism:

1. **Axioms C4–C5 and the Omission of Objects (§1, p. 238):**
   They define a category $\mathfrak{A} = \{A, \alpha\}$ via objects $A$ and mappings $\alpha$, with partial composition $\alpha_2 \alpha_1$ and identities $e_A$. They immediately observe:
   > *"These two axioms assert that the rule $A \to e_A$ provides a one-to-one correspondence between the set of all objects of the category and the set of all its identities. It is thus clear that the objects play a secondary role, and could be entirely omitted from the definition of a category. However, the manipulation of the applications would be slightly less convenient were this done."*
2. **The Mapping Function Determines the Functor (§3, Theorem 3.1, p. 242):**
   They prove that a functor $T$ is completely specified by its mapping function $T(\alpha)$, because the object function is uniquely determined by the identities:
   $$e_{T(A)} = T(e_A)$$
   They explicitly state that the mapping function *"is the more important of the two."*
3. **Categories as Mere Auxiliary Domains (§6, p. 247):**
   Addressing Russell's paradox when defining the category of all sets or groups, they state:
   > *"It should be observed first that the whole concept of a category is essentially an auxiliary one; our basic concepts are essentially those of a functor and of a natural transformation... The idea of a category is required only by the precept that every function should have a definite class as domain and a definite class as range, for the categories are provided as the domains and ranges of functors. Thus one could drop the category concept altogether and adopt an even more intuitive standpoint, in which a functor such as 'Hom' is not defined over the category of 'all' groups, but for each particular pair of groups which may be given."*

---

#### 4. The Degrees of Invariance & The Torsion-Splitting Obstruction (§16 & §18, pp. 263–270)

In Chapter III, Eilenberg and Mac Lane show that the functorial method refines classical Felix Klein invariance (*Erlanger Programm*, p. 237).

##### The Stratification of Group-Theoretic Invariants (§16, p. 265)
Classically, the commutator subgroup $C(G)$, the center $Z(G)$, and the automorphism group $\text{Aut}(G)$ are all regarded as "characteristic" or "invariant" subgroups. Functoriality reveals that they belong to radically different invariance strata:
- **$C(G)$ is a functor under *all homomorphisms into*:** For any $\gamma : G_1 \to G_2$, $\gamma(C(G_1)) \subseteq C(G_2)$.
- **$Z(G)$ fails under general homomorphisms:** A homomorphism can map a central element to a non-central element. $Z(G)$ becomes a subfunctor of the identity only when restricted to **homomorphisms *onto***.
- **$\text{Aut}(G)$ fails under non-isomorphisms:** It becomes a functor only when restricted to **isomorphisms *onto***.

##### The Non-Naturality of Torsion Splittings (§18, Theorems 18.1 & 18.2, pp. 268–270)
Every finitely generated discrete abelian group $G$ decomposes as a direct product:
$$G \cong F(G) \times T(G)$$
where $T(G)$ is the torsion subgroup and $F(G)$ is free abelian.
- While $T$ is a genuine subfunctor of the identity ($T \subset I$), **Theorem 18.1** proves there is **no subfunctor $F \subset I$** such that $G = F(G) \times T(G)$. Any automorphism of $\mathbb{Z} \times \mathbb{Z}/m\mathbb{Z}$ shears the free generator into the torsion subgroup.
- **Theorem 18.2** proves that there is **no natural transformation $\tau : I/T \to I$** providing an embedding $G/T(G) \hookrightarrow G$.
  Testing on $G_m = \mathbb{Z} \times \mathbb{Z}/m\mathbb{Z}$ forces $[\tau(G_m)](a) = (m t_m a, 0)$. Testing against homomorphisms $\beta : G_m \to G_n$ forces:
  $$m t_m = n t_n \quad \text{for all } m, n$$
  Holding $m$ fixed and letting $n \to \infty$ produces an immediate arithmetic contradiction.
- **The Finite Boundary:** Eilenberg and Mac Lane explicitly note that if you restrict to any *finite* family of groups, you can always fake naturality by multiplying by $\text{lcm}(|T(G_i)|)$! Non-naturality is an asymptotic obstruction visible only across infinite classes.

---

#### 5. Preorders as Thin Categories $\mathfrak{C}_P$ (§20, pp. 272–273)

In Section 20, Eilenberg and Mac Lane establish the direct bridge between preorders and categories:
- Let $P$ be a quasi-ordered set ($p_1 \le p_2$).
- Define the category $\mathfrak{C}_P$: objects are elements $p \in P$; morphisms are pairs $(p_2, p_1)$ with $p_1 \le p_2$.
- **Thinness Property:** Any two morphisms with the same domain and range are equal:
  $$\forall p_1, p_2, \quad \text{Subsingleton } (p_1 \longrightarrow p_2)$$
- **Functors:** A covariant functor $T : \mathfrak{C}_P \to \mathfrak{C}_Q$ is *identically* an order-preserving (monotone) map. A contravariant functor is an order-reversing (antitone) map.
- **Natural Transformations:** For two monotone maps $T, S : P \to Q$, a natural transformation $\tau : T \implies S$ exists if and only if:
  $$\forall p \in P, \quad T(p) \le S(p)$$
  Naturality squares commute automatically due to thinness!
- **Adjunctions:** An adjunction between thin categories is *identically* an order-theoretic Galois connection:
  $$L(p) \le q \iff p \le R(q)$$
  This provides our explicit return path from Tier III back to Domain A (`Exact.Ground.Order.Galois`).

---

#### 6. The Appendix: Faithful Representations and the Destruction of Internal Order (pp. 292–294)

The paper closes with an appendix proving that every category has a faithful representation into the category of sets $\mathfrak{S}$ via $R(A) = \{\alpha \mid r(\alpha) = A\}$ with left composition $[R(\alpha)]\xi = \alpha \xi$ (the historical ancestor of the Yoneda embedding).

They immediately expose the fatal flaw of this representation:
> *"Most of the categories which we have considered have an intrinsic partial order. For instance, in the categories $\mathfrak{S}$, $\mathfrak{X}$, and $\mathfrak{G}$ the concepts of subset, subspace, and subgroup furnish a partial order. In view of (I), $A_1 \ne A_2$ implies that $R(A_1)$ and $R(A_2)$ are disjoint, so that the representation $R$ destroys this order completely."*

To represent groups faithfully in sets *while preserving their intrinsic subgroup partial order*, they show one must pair **two functors**:
1. The underlying set functor $R_1(G)$.
2. The ternary multiplication-relation subfunctor $R_2(G) \subseteq R_1(G) \times R_1(G) \times R_1(G)$ encoding the group graph $g_1 g_2 = g$.

---

### II. How to Model Our Architecture on This Ground

Our close reading reveals the complete blueprint for how `Exact` must be organized:

```
[TIER I: THE AUTONOMOUS GROUND]
  ├── Domain A: Exact.Ground.Order     -- Preorders, Posets, Lattices, Galois Connections (COMPLETE)
  ├── Domain B: Exact.Ground.Word      -- Free Words, Monoids, Word Normal Forms
  └── Domain C: Exact.Ground.Algebra   -- Minimal Rings, Modules, Linear Maps, Functionals
         │
         ▼
[THE PRE-CATEGORICAL NATURALITY SUITE: Exact.Ground.Algebra.Naturality]
  ├── Module.lean      -- Minimal R-modules and linear maps
  ├── Dual.lean        -- Linear functionals M* = Hom_R(M, R) and transpose f*
  ├── DoubleDual.lean  -- Canonical evaluation ev_M : M → M** and Commutation Theorem (rfl)
  └── Obstruction.lean -- Mac Lane Footnote 2: Bilinear Invariance Obstruction for M ≅ M*
         │
         ▼
[THE ELABORATION SUBSYSTEM: Exact.Elab]
  ├── Core.lean        -- Deterministic AST pattern matchers & PEA error reporting
  └── Algebra.lean     -- Scoped morphism projection (f ⬝ x) and canonical binders
         │
         ▼
[THE TACTIC SUBSYSTEM: Exact.Tactics]
  ├── Order.lean       -- order_squeeze (O(1) antisymmetry solver from local hypotheses)
  └── Algebra.lean     -- eval_unfold (deterministic reduction of ev(m)(ϕ) ↦ ϕ(m))
         │
         ▼
[TIER III: THE GROUNDED CATEGORICAL ASCENT: Exact.Category]
  ├── Quiver.lean, Core.lean, Functor.lean, Natural.lean, Adjunction.lean
  └── Retraction to Thin Categories (re-deriving Domain A)
```

---

### III. The Methodological Laws Enforced

1. **Law 1 (Autonomous Ground):** No category-theoretic imports in `Exact.Ground.Algebra.Naturality`. The commutation of the double-dual square must be proven strictly as an identity in elementary linear algebra.
2. **Law 2 (Comparative Realization):** Naturality is contrasted against its exact negative counterpart: the unconditional commutation of $M \to M^{**}$ versus the bilinear collapse of $M \to M^*$ under homotheties $\lambda = 2 \cdot \text{id}_M$.
3. **Law 3 (Atomic Erlangen Stratification):** Unbundle operations from algebraic carriers.
4. **Law 4 (Proof-Relevance over Truth-Values):** Preorders are categories where $\text{Hom}(p_1, p_2)$ is a subsingleton; categories generalize preorders by permitting multiple witness paths.
5. **Law 5 (Projective Returnability):** Categorical natural transformations restricted to thin categories $\mathfrak{C}_P$ must re-derive pointwise inequality of monotone functions $T(p) \le S(p)$.

This constitutes the permanent foundational record for the grounded genesis of naturality.
