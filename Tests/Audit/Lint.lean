import Exact
import Batteries.Tactic.Lint

-- Run silent Batteries linters across `Exact` (fails compilation on any lint violation).
-- `unusedArguments` is enabled in Phase 2 once dead Pullback/Pushout/Factorization parameters are removed.
#lint- only impossibleInstance nonClassInstance simpNF simpComm checkType synTaut unusedHavesSuffices in Exact
