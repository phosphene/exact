import Exact
import Tests.Audit.Hygiene
import Tests.Audit.ModuleGraph
import Tests.Audit.Axioms
import Tests.Audit.Lint
import Tests.Tactics.MicroTactics
import Tests.Compute.OrderCompute
import Tests.Compute.NaturalityCompute
import Tests.Compute.HomologicalCompute
import Tests.Properties.OrderProps
import Tests.Properties.CategoryProps
import Tests.Properties.HomologicalProps
import Tests.Properties.Falsification
import Tests.Models.CounterModels
import Tests.API.ExactAPI

def main : IO UInt32 := do
  IO.println "============================================================"
  IO.println "=== PHOSPHENE EXACT DFT VERIFICATION SUITE               ==="
  IO.println "============================================================"

  IO.println "=== [Layer 1a] Source Encoding & Micro-Module Budget ==="
  let hRes ← Exact.Audit.runAudit
  if hRes != 0 then return hRes

  IO.println "=== [Layer 1b] Kernel Module Graph (Tier I Isolation & Core Purity) ==="
  Exact.Audit.runModuleGraphAudit

  IO.println "=== [Layer 1c] Kernel Axioms & Strict Computability ==="
  Exact.Audit.auditExactAxioms (enforceComputable := true)

  IO.println "=== [Layer 2] Executable Oracle Suites (Order, Naturality, FinVect 5) ==="
  Tests.Compute.runOrderComputeOracles
  Tests.Compute.runNaturalityComputeOracles
  Tests.Compute.runHomologicalComputeOracles

  IO.println "=== [Layer 3a] Plausible Randomized Property Suites ==="
  Tests.Properties.runOrderProperties
  Tests.Properties.runCategoryProperties
  Tests.Properties.runHomologicalProperties

  IO.println "=== [Layer 3b] Plausible Negative / Counterexample Falsification ==="
  Tests.Properties.runFalsificationTests

  IO.println "=== [Layer 4] Micro-Tactic Kernel Expr Verification ==="
  Tests.Tactics.verifyOrderSqueezeKernelExpr

  IO.println "============================================================"
  IO.println "=== ALL 5 PHOSPHENE EXACT DFT TEST LAYERS PASSED         ==="
  IO.println "============================================================"
  return 0
