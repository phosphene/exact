import Exact.Ground.Order.Ordering.Core
import Exact.Ground.Order.Ordering.Strict
import Exact.Ground.Order.Ordering.Bridge
import Exact.Ground.Order.Ordering.Equivalence
import Exact.Ground.Order.Ordering.Quotient
import Exact.Ground.Order.Ordering.Models

/-!
# Exact.Ground.Order.Ordering (Assembled Orderings & Poset Reflection)

A fully decomposed formalization of Saunders Mac Lane & Garrett Birkhoff (1941),
*A Survey of Modern Algebra*, Chapter XI ("Partially Ordered Sets", pp. 311–314).

## Module Architecture & Decomposed Spaces of Thought
1. `Exact.Ground.Order.Ordering.Core`:
   Weak order hierarchy: `Preorder`, `Poset`, `LinearOrder` over `α`.
2. `Exact.Ground.Order.Ordering.Strict`:
   Strict order hierarchy: `StrictOrder`, `StrictLinearOrder`, asymmetry, trichotomy.
3. `Exact.Ground.Order.Ordering.Bridge`:
   Strict-to-weak (`ofStrict`) and weak-to-strict (`ofWeak`) order functors with round-trip bijections.
4. `Exact.Ground.Order.Ordering.Equivalence`:
   Mutual-bound equivalence relation `x ~ y := x ≤ y ∧ y ≤ x` forming canonical `Setoid`.
5. `Exact.Ground.Order.Ordering.Quotient`:
   Poset reflection: canonical functor quotienting a `Preorder` by `~` to construct a genuine `Poset`.
6. `Exact.Ground.Order.Ordering.Models`:
   Organic boundary models: `natDvd` (non-linear poset on Nat) and `intDvd` (preorder failing poset on Int).
-/
