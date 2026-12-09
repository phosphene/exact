import Exact.Return.ModuleCat
import Exact.Return.ModuleCatAdd
import Exact.Return.ModuleCatBiprod
import Exact.Return.ModuleCat.Dual

/-!
# Exact.Return (Root Facade for Meserve Deductive Return Loops)

Re-exports Meserve return loop modules connecting higher categories back to Tier I Ground:
- `Exact.Return.ModuleCat`: Bundled modules as a category (`ModuleCat R`).
- `Exact.Return.ModuleCatAdd`: Preadditive structure on `ModuleCat R`.
- `Exact.Return.ModuleCatBiprod`: Zero object and binary biproducts in `ModuleCat R`.
- `Exact.Return.ModuleCat.Dual`: Duality functor $T$, double-dual functor $T^2$, and canonical evaluation natural transformation $\tau : \operatorname{Id} \implies T^2$.
-/
