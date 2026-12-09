import Lean

namespace Exact.Audit

open Lean

def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

def auditAllDeclarations (env : Environment) (prefixName : Name) :
    CoreM (Nat × List (Name × Name) × List Name) := do
  let mut total := 0
  let mut forbiddenList : List (Name × Name) := []
  let mut noncompList : List Name := []
  for (declName, _) in env.constants.map₁.toList do
    if prefixName.isPrefixOf declName then
      total := total + 1
      let axs ← collectAxioms declName
      for ax in axs do
        if !allowedAxioms.contains ax then
          forbiddenList := (declName, ax) :: forbiddenList
      if Lean.isNoncomputable env declName then
        noncompList := declName :: noncompList
  return (total, forbiddenList, noncompList)

def auditExactAxioms (enforceComputable : Bool := false) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Exact }] {}
  let ((total, forbiddenList, noncompList), _) ←
    (auditAllDeclarations env `Exact).toIO { fileName := "", fileMap := default } { env := env }
  if !forbiddenList.isEmpty then
    let errs := forbiddenList.map fun (d, ax) => s!"    - `{d}` depends on forbidden axiom `{ax}`"
    throw <| IO.userError s!"[AXIOMS FAIL] Forbidden axioms detected in Exact environment:\n{String.intercalate "\n" errs}"
  if enforceComputable && !noncompList.isEmpty then
    let errs := noncompList.map fun d => s!"    - `{d}` is noncomputable"
    throw <| IO.userError s!"[COMPUTABILITY FAIL] Noncomputable declarations in Exact:\n{String.intercalate "\n" errs}"
  IO.println s!"  [PASS] Axioms: audited {total} declarations in compiled `Exact` environment (0 forbidden axioms, {noncompList.length} noncomputable)."

end Exact.Audit
