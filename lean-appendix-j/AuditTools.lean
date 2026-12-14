import Lean
import Lean.Util.CollectAxioms

open Lean Elab Command
/-- Read the public ledger, require every export to exist in the kernel environment,
and traverse the union of their proof and type dependencies using Lean's axiom collector. -/
elab "#auditLedger " path:str : command => do
  let raw ← IO.FS.readFile path.getString
  let lines := (raw.splitOn "\n").drop 1 |>.filter (fun l => !l.isEmpty)
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut roots : Array Name := #[]
  let mut theorems := 0
  for line in lines do
    let name := ((line.splitOn "\t").head!).toName
    let some decl := env.checked.get.find? name | throwError "Missing declaration {name}"
    if decl matches .thmInfo _ then theorems := theorems + 1
    if seen.contains name then throwError "Duplicate audit root {name}"
    seen := seen.insert name
    roots := roots.push name
  if roots.isEmpty then throwError "Empty declaration ledger"
  let (_, result) := ((roots.forM CollectAxioms.collect).run env).run {}
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for a in result.axioms do
    unless allowed.contains a do throwError "Unapproved axiom {a}"
  logInfo m!"Audited {roots.size} distinct declarations, including {theorems} theorems. Transitive axiom union: {result.axioms}."

