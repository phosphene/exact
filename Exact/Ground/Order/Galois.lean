import Exact.Ground.Order.Galois.Map
import Exact.Ground.Order.Galois.Connection
import Exact.Ground.Order.Galois.UnitCounit
import Exact.Ground.Order.Galois.Closure
import Exact.Ground.Order.Galois.Preservation
import Exact.Ground.Order.Galois.Realizations.Image
import Exact.Ground.Order.Galois.Realizations.Bounds

/-!
# Exact.Ground.Order.Galois (Galois Connections, Duality, & Closure Operators)

A fully decomposed formalization of Garrett Birkhoff & Saunders Mac Lane (1941),
*A Survey of Modern Algebra*, Chapters XI and XV, and Saunders Mac Lane (1971),
*Categories for the Working Mathematician*, Chapter IV ("Adjunctions").

## Decomposed Micro-Module Architecture
1. `Exact.Ground.Order.Galois.Map`:
   `IsMonotone`, `IsAntitone`, composition laws, and the `OrderDual` bridge.
2. `Exact.Ground.Order.Galois.Connection`:
   Covariant `IsGalois` (adjunction) and antitone `IsAntitoneGalois`, monotonicity proofs.
3. `Exact.Ground.Order.Galois.UnitCounit`:
   Adjoint unit `η : p ≤ u(l(p))`, counit `ε : l(u(q)) ≤ q`, triangle squeeze identities.
4. `Exact.Ground.Order.Galois.Closure`:
   `IsExtensive`, `IsIdempotent`, `IsClosureOp`, and the round-trip closure theorem `c = u ∘ l`.
5. `Exact.Ground.Order.Galois.Preservation`:
   Left adjoints preserve joins, right adjoints preserve meets, antitone join-to-meet conversion.
6. `Exact.Ground.Order.Galois.Realizations.Image`:
   Direct image ⊣ inverse image adjunction (`image_preimage_galois`) with closure defect.
7. `Exact.Ground.Order.Galois.Realizations.Bounds`:
   Upper and lower bounds antitone Galois correspondence (`bounds_antitone_galois`).
-/
