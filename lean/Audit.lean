import Ericksen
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
  for line in lines do
    let name := ((line.splitOn "\t").head!).toName
    unless (env.checked.get.find? name).isSome do throwError "Missing declaration {name}"
    if seen.contains name then throwError "Duplicate audit root {name}"
    seen := seen.insert name
    roots := roots.push name
  if roots.isEmpty then throwError "Empty declaration ledger"
  let (_, result) := ((roots.forM CollectAxioms.collect).run env).run {}
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for a in result.axioms do
    unless allowed.contains a do throwError "Unapproved axiom {a}"
  logInfo m!"Audited {roots.size} distinct declarations. Transitive axiom union: {result.axioms}."

#auditLedger "results.tsv"

#print axioms Ericksen.Variable.finite_incompressible_classification
#print axioms Ericksen.Variable.incompressible_iff_listed_of_interior_and_dimension
#print axioms Ericksen.Variable.finite_universal_of_listed_germ
