import Exact.Ground.Order.Lattice.Dual
import Exact.Ground.Order.Lattice.Universal
import Exact.Ground.Order.Lattice.OrderLattice
import Exact.Ground.Order.Lattice.Consistency
import Exact.Ground.Order.Lattice.Hierarchy
import Exact.Ground.Order.Lattice.Realizations.Linear
import Exact.Ground.Order.Lattice.Realizations.Div
import Exact.Ground.Order.Lattice.Realizations.Set
import Exact.Ground.Order.Lattice.Realizations.Obstructions

/-!
# Exact.Ground.Order.Lattice (Order Duality & Universal Extrema)

A fully decomposed formalization of Garrett Birkhoff & Saunders Mac Lane (1941),
*A Survey of Modern Algebra*, Chapter XI, Sections 11.6 ("Partial Orderings") and
11.7 ("Lattices").

## Decomposed Micro-Module Architecture
1. `Exact.Ground.Order.Lattice.Dual`:
   Order duality functor `OrderDual α`, `toDual`/`ofDual`, preserving Preorder, Poset, LinearOrder.
2. `Exact.Ground.Order.Lattice.Universal`:
   External universal extrema `IsMeet` and `IsJoin`, universal factorizations, Preorder mutual bounds.
3. `Exact.Ground.Order.Lattice.OrderLattice`:
   `OrderLattice` class, Poset uniqueness via antisymmetry squeeze, Duality Theorem (`IsMeet ↔ IsJoin`).
4. `Exact.Ground.Order.Lattice.Consistency`:
   The BM41 Consistency Principle (`a ≤ b ↔ inf a b = a ↔ sup a b = b`), absorption, commutativity, idempotence.
5. `Exact.Ground.Order.Lattice.Hierarchy`:
   Semidistributive inequality, `IsModularLattice`, `IsDistributiveLattice`, `BooleanLattice`.
6. `Exact.Ground.Order.Lattice.Realizations.Linear`:
   Linear chains as distributive lattices (`min_isMeet`, `max_isJoin`).
7. `Exact.Ground.Order.Lattice.Realizations.Div`:
   Divisibility lattice on Nat (`natGcd_isMeet`, `natLcm_isJoin`).
8. `Exact.Ground.Order.Lattice.Realizations.Set`:
   Subset/Predicate Boolean lattice (`setInter_isMeet`, `setUnion_isJoin`).
9. `Exact.Ground.Order.Lattice.Realizations.Obstructions`:
   Negative boundary sentinel: the 4-element Bowtie poset proving `Poset ↛ Lattice` (`bowtie_no_join`).
-/
