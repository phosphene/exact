import Exact.Functor.Core.Prefunctor
import Exact.Functor.Core.Preservation
import Exact.Functor.Core.Functor
import Exact.Functor.Core.Natural
import Exact.Functor.Core.Free

/-!
# Exact.Functor.Core (Root Facade for Functors & Natural Transformations)

## Conceptual Genealogy
- Garrett Birkhoff & Saunders Mac Lane (1941), Chapter VI.5 & XI.2.
- Samuel Eilenberg & Saunders Mac Lane (1945), Sections 3 & 5.
- Saunders Mac Lane (1971), Chapter I.3–4 & II.7.

## Content
Unified re-export facade for decomposed functor layers:
- `Exact.Functor.Core.Prefunctor`: Raw quiver morphisms (`Prefunctor`).
- `Exact.Functor.Core.Preservation`: Preservation laws (`PreservesId`, `PreservesComp`).
- `Exact.Functor.Core.Functor`: Bundled Mac Lane functors (`Functor`).
- `Exact.Functor.Core.Natural`: Decoupled naturality and natural transformations (`IsNatural`, `NatTrans`).
- `Exact.Functor.Core.Free`: Universal evaluation of paths and free category functors (`evalFreePath`, `evalFreeFunctor`).
-/
