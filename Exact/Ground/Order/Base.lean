import Exact.Ground.Order.Base.Meserve
import Exact.Ground.Order.Base.Ring
import Exact.Ground.Order.Base.MacLane
import Exact.Ground.Order.Base.Realizations
import Exact.Ground.Order.Base.Obstructions

/-!
# Exact.Ground.Order.Base (The Operational Ground of Order)

A fully decomposed formalization of Bruce E. Meserve (1953), *Fundamental Concepts of Algebra*,
§ 1-13, and Saunders Mac Lane & Garrett Birkhoff (1941), *A Survey of Modern Algebra*,
Chapter I, Section 3 ("Ordered Domains", pp. 8–10).

## Module Architecture & Decomposed Spaces of Thought
1. `Exact.Ground.Order.Base.Meserve`:
   The Meserve Genetic Track: operational carriers without inverses, `OrderSubbase`,
   `AddOrderBase`, `MulOrderBase`, induced orderings, transitivity from associativity.
2. `Exact.Ground.Order.Base.Ring`:
   Minimal Commutative Ring structure (`CommRing`) and foundational algebraic lemmas.
3. `Exact.Ground.Order.Base.MacLane`:
   The Mac Lane Ring Track: `PositiveCone`, difference orderings (`lt`, `le`),
   squares are positive (`squares_pos`, Theorem 1), and unity is positive (`one_pos`, Theorem 2).
4. `Exact.Ground.Order.Base.Realizations`:
   Concrete models and boundaries: `singletonOneSubbase` transitivity failure, `natPositiveAddBase`,
   `natDivisibilityBase` non-linearity, and decomposed `nat_trichotomy`.
5. `Exact.Ground.Order.Base.Obstructions`:
   Mac Lane § 1.3 Exercise 2: Complex non-orderability obstruction (`complex_obstruction`).
-/
