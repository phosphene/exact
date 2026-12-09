import Lean

namespace Exact.Audit

open Lean

private def hasAnyPrefix (modName : Name) (prefixes : List Name) : Bool :=
  prefixes.any fun p => p.isPrefixOf modName

private def checkForbiddenImports (label : String) (roots : Array Name)
    (forbiddenPrefixes : List Name) : IO Unit := do
  initSearchPath (← findSysroot)
  let imports := roots.map fun m => { module := m : Import }
  let env ← importModules imports {}
  let mut violations : List Name := []
  for modName in env.allImportedModuleNames do
    if hasAnyPrefix modName forbiddenPrefixes then
      violations := modName :: violations
  if !violations.isEmpty then
    let errs := violations.map fun m => s!"    - forbidden import `{m}`"
    throw <| IO.userError s!"[MODULE GRAPH FAIL] {label}:\n{String.intercalate "\n" errs}"
  IO.println s!"  [PASS] ModuleGraph ({label}): audited {env.allImportedModuleNames.size} transitive imports."

/-- Kernel-level Tier I isolation test:
    `Exact.Ground.*` must have zero transitive imports from higher categorical/homological tiers
    or external libraries. -/
def auditTierOneIsolation : IO Unit := do
  let groundRoots : Array Name := #[
    `Exact.Ground.Order.Base,
    `Exact.Ground.Order.Relation,
    `Exact.Ground.Order.WellOrdered,
    `Exact.Ground.Order.Ordering,
    `Exact.Ground.Order.Lattice,
    `Exact.Ground.Order.Galois,
    `Exact.Ground.Order.Return,
    `Exact.Ground.Algebra.Naturality
  ]
  let forbidden : List Name := [
    `Exact.Category, `Exact.Syntax, `Exact.Functor, `Exact.Homological,
    `Exact.Return, `Exact.Model, `Exact.Tactics,
    `Batteries, `Plausible, `Aesop, `Mathlib
  ]
  checkForbiddenImports "Tier I Ground Isolation" groundRoots forbidden

/-- Kernel-level core dependency purity test:
    `Exact` must have zero transitive imports from external packages (`Batteries`, `Plausible`, `Aesop`, `Mathlib`). -/
def auditCorePurity : IO Unit := do
  let forbidden : List Name := [`Batteries, `Plausible, `Aesop, `Mathlib]
  checkForbiddenImports "Exact Core Purity" #[`Exact] forbidden

def runModuleGraphAudit : IO Unit := do
  auditTierOneIsolation
  auditCorePurity

end Exact.Audit
