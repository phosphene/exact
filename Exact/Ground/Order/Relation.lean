import Exact.Ground.Order.Relation.Core
import Exact.Ground.Order.Relation.Properties
import Exact.Ground.Order.Relation.Trichotomy
import Exact.Ground.Order.Relation.Bridge.Meserve
import Exact.Ground.Order.Relation.Bridge.MacLane
import Exact.Ground.Order.Relation.Compatibility
import Exact.Ground.Order.Relation.RingTheorems
import Exact.Ground.Order.Relation.Inversion
import Exact.Ground.Order.Relation.Returnability
import Exact.Ground.Order.Relation.Integral
import Exact.Ground.Order.Relation.Boundary

/-!
# Exact.Ground.Order.Relation (Detached Binary Relations & Two-Stratum Modularity)

A fully decomposed formalization of Saunders Mac Lane & Garrett Birkhoff (1941),
*A Survey of Modern Algebra*, Chapter I, Section 2 ("Binary Relations", pp. 6–7)
and Section 3 ("Ordered Domains", pp. 8–10).

## Module Architecture & Decomposed Spaces of Thought
1. `Exact.Ground.Order.Relation.Core`:
   Pure Stratum A relational carrier `Rel`, converse duality (`converse`), strict-to-weak
   (`toWeak`), weak-to-strict (`toStrict`), relational composition (`comp`), and involution.
2. `Exact.Ground.Order.Relation.Properties`:
   Stratum A atomic relational predicates (`IsRefl` through `IsTotal`), converse-duality quartet,
   and strict/weak preservation theorems.
3. `Exact.Ground.Order.Relation.Trichotomy`:
   Exhaustive disjoint partition of pairs (`IsTrichotomous`), trichotomy consequences (irreflexivity,
   asymmetry, totality of weak closure), and converse invariance.
4. `Exact.Ground.Order.Relation.Bridge.Meserve`:
   Genetic transition from operational base witnesses to strict forward relations without inverses:
   `AddOrderBase.toRel` and `MulOrderBase.toRel`, with transitivity from associativity.
5. `Exact.Ground.Order.Relation.Bridge.MacLane`:
   Algebraic cone forward bridge: `PositiveCone.toRel`, `PositiveCone.lt`, transitivity from
   additive closure, and trichotomy from cone trichotomy.
6. `Exact.Ground.Order.Relation.Compatibility`:
   Stratum B interface: `IsAddCompatible`, `IsAddCancelCompatible`, `IsMulPosCompatible`,
   and `IsLeftMulCompatible`.
7. `Exact.Ground.Order.Relation.RingTheorems`:
   Mac Lane § 1.3 ring compatibility theorems: addition to inequalities, cancellation, positive
   scaling, and subtraction inversion.
8. `Exact.Ground.Order.Relation.Inversion`:
   Negative multiplication and converse inversion theorem (`toRel_mul_neg_inversion`).
9. `Exact.Ground.Order.Relation.Returnability`:
   Unit 4 Meserve-Mac Lane Return Bridge: `relToPositiveCone` recovering the cone from relational
   axioms without loss of information.
10. `Exact.Ground.Order.Relation.Integral`:
    Zero-divisor deduction from positive cones (`positiveCone_no_zero_divisors`, Exercise 10).
11. `Exact.Ground.Order.Relation.Boundary`:
    Hilbertian boundary model (`swappedLt` on `Nat`) demonstrating the strict logical
    independence of Stratum B from Stratum A.
-/
