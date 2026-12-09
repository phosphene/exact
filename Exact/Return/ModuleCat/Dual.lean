import Exact.Return.ModuleCat.Dual.Contravariant
import Exact.Return.ModuleCat.Dual.DoubleDual
import Exact.Return.ModuleCat.Dual.EvaluationTrans

/-!
# Exact.Return.ModuleCat.Dual (Root Facade for Module Duality and Double Dual Functors)

## Conceptual Genealogy
- Samuel Eilenberg & Saunders Mac Lane (1945), "General Theory of Natural Equivalences",
  Introduction, pp. 231–233; Sections 3, 4, and 5, pp. 241–251.

Re-exports module duality functors and canonical natural transformations:
- `Exact.Return.ModuleCat.Dual.Contravariant`: $T : (\text{ModuleCat } R)^{\text{op}} \⥤ \text{ModuleCat } R$.
- `Exact.Return.ModuleCat.Dual.DoubleDual`: $T^2 : \text{ModuleCat } R \⥤ \text{ModuleCat } R$.
- `Exact.Return.ModuleCat.Dual.EvaluationTrans`: Canonical natural transformation $\tau : \operatorname{Id} \implies T^2$.
-/
