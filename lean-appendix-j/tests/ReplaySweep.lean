import Lean
import Lean.Replay

open Lean

/- Optional second check. Run with lake env lean --run tests/ReplaySweep.lean
after the ordinary build. The coframe check also replays the new
integration theorems with only the earlier PaperThird adapter imported.
Read the new declarations separately and ask Lean's kernel to
recheck the proof terms without running the original tactics. -/
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let coframe := args == ["--coframe"]
  unless coframe || args.isEmpty do throw <| IO.userError "Expected [--coframe]"
  let base ← if coframe then importModules #[{module := `PaperThird}] {}
    else importModules #[{module := `AppendixJ.ThirdFrame}, {module := `AppendixJ.BalanceMinors}] {}
  let map ← IO.FS.readFile "paper-map.tsv"
  let mut names : Array Name := #[]
  let mut modules : Array Name := #[]
  for row in map.splitOn "\n" do
    if let name :: file :: _ := row.splitOn "\t" then
      if name.startsWith "Ericksen.AppendixJ.Sweep." then
        names := names.push name.toName
        let mod := ((file.dropRight 5).replace "/" ".").toName
        unless modules.contains mod do modules := modules.push mod
  if names.isEmpty then throw <| IO.userError "No standalone declarations found"
  if coframe then
    let count := names.size
    let path ← IO.FS.readFile "integration/paper-map.tsv"
    for row in path.splitOn "\n" do
      if let name :: "integration/PaperSweep.lean" :: _ := row.splitOn "\t" then
        names := names.push name.toName
    if count == names.size then throw <| IO.userError "No integration declarations found"
    modules := modules.push `PaperSweep
  let mut decls : Std.HashMap Name ConstantInfo := {}
  for mod in modules do
    if (base.getModuleIdx? mod).isSome then throw <| IO.userError s!"Already imported {mod}"
    let (data, _) ← readModuleData (← findOLean mod)
    for c in data.constants do
      unless base.contains c.name do decls := decls.insert c.name c
  for n in names do
    let some c := decls[n]? | throw <| IO.userError s!"Missing new declaration {n}"
    if c.isUnsafe || c.isPartial || c matches .axiomInfo _ then
      throw <| IO.userError s!"Ineligible declaration {n}"
  let checked ← base.replay decls
  for n in names do
    unless checked.contains n do throw <| IO.userError s!"Replay missed {n}"
  IO.println s!"Kernel replay passed for {names.size} mapped declarations in {modules.size} modules."
