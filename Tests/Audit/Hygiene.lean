import Lean

namespace Exact.Audit

/-- Maximum allowed line count for micro-modules under `Exact/`. -/
def maxMicroModuleLines : Nat := 90

private def checkFileEncoding (path : System.FilePath) (enforceLineCap : Bool) : IO Unit := do
  let bytes ← IO.FS.readBinFile path
  match String.fromUTF8? bytes with
  | none =>
    throw <| IO.userError s!"[HYGIENE FAIL] Invalid UTF-8 sequence in {path}"
  | some text =>
    for c in text.toList do
      let val := c.val.toNat
      if val < 32 && val != 10 && val != 13 && val != 9 then
        throw <| IO.userError
          s!"[HYGIENE FAIL] Stray control character (0x{Nat.toDigits 16 val}) in {path}"
    if enforceLineCap then
      let lineCount := (text.splitOn "\n").length - (if text.endsWith "\n" then 1 else 0)
      if lineCount > maxMicroModuleLines then
        throw <| IO.userError
          s!"[HYGIENE FAIL] {path} has {lineCount} lines (exceeds DFT micro-module cap of {maxMicroModuleLines})"

/-- Audits UTF-8 validity, control-character absence, and optional <= 90-line DFT cap.
    (Zero `sorryAx` is enforced soundly at the kernel level in `Tests.Audit.Axioms`.) -/
def auditSourceTree (root : System.FilePath) (enforceLineCap : Bool) : IO Unit := do
  let mut count := 0
  for entry in (← root.walkDir) do
    if entry.extension == some "lean" then
      count := count + 1
      checkFileEncoding entry enforceLineCap
  let capMsg := if enforceLineCap then s!", all <= {maxMicroModuleLines} lines" else ""
  IO.println s!"  [PASS] Hygiene: audited {count} files under `{root}` (valid UTF-8, zero control chars{capMsg})."

def runAudit : IO UInt32 := do
  checkFileEncoding "Exact.lean" false
  checkFileEncoding "Tests.lean" false
  auditSourceTree "Exact" true
  auditSourceTree "Tests" false
  return 0

end Exact.Audit
