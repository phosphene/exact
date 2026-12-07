import Exact.Ground.Order.WellOrdered.Core
import Exact.Ground.Order.WellOrdered.Minimal
import Exact.Ground.Order.WellOrdered.Linearity
import Exact.Ground.Order.WellOrdered.Gap
import Exact.Ground.Order.WellOrdered.Predecessor
import Exact.Ground.Order.WellOrdered.Induction
import Exact.Ground.Order.WellOrdered.Bounded

/-!
# Exact.Ground.Order.WellOrdered (The Well-Ordering Principle)

A fully decomposed formalization of Saunders Mac Lane & Garrett Birkhoff (1941),
*A Survey of Modern Algebra*, Chapter I, Section 4 ("The Well-Ordering Principle", pp. 11–12).

## Module Architecture & Decomposed Spaces of Thought
1. `Exact.Ground.Order.WellOrdered.Core`:
   Atomic predicates `IsNonemptySub`, `IsLeast`, `HasLeast`, `IsWellOrderedSub`, and
   hereditariness (`isWellOrderedSub_subset`, Exercise 3).
2. `Exact.Ground.Order.WellOrdered.Minimal`:
   Strict-order predicates `IsMinimal`, `HasMinimal`, `IsWellFoundedSub`, and the equivalence
   theorem under trichotomy (`wellFounded_iff_wellOrdered_of_trichotomous`).
3. `Exact.Ground.Order.WellOrdered.Linearity`:
   Proof that well-ordering unconditionally forces linearity on subsets by testing `Pair x y`
   (`isWellOrderedSub_total`).
4. `Exact.Ground.Order.WellOrdered.Gap`:
   Theorem 3: Proof of the discrete gap $\neg \exists c, 0 < c < 1$ via square contraction $x^2 < x$.
5. `Exact.Ground.Order.WellOrdered.Predecessor`:
   Algebra of immediate predecessors: $m - (m - 1) = 1$, $(m - 1) + 1 = m$, and $m - 1 < m$.
6. `Exact.Ground.Order.WellOrdered.Induction`:
   Theorem 4: Deduction of Mathematical Induction from Well-Ordering, with flat branch lemmas.
7. `Exact.Ground.Order.WellOrdered.Bounded`:
   Exercise 5: Lower/upper bounds, greatest elements, and duality under `Rel.converse`.
-/
