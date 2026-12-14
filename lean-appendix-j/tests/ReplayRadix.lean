import Lean
import Lean.Replay

open Lean

/- Optional second check. Run with lake env lean --run tests/ReplayRadix.lean
after the ordinary build. An equivalent split run uses --minors
and --points in separate processes. The second pass uses RadixForm from the first.
The --coframe pass checks the new adapter against these results.
The default pass replays both standalone groups together. -/
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let coframe := args == ["--coframe"]
  let minors := args == ["--minors"]
  let points := args == ["--points"]
  unless coframe || minors || points || args.isEmpty do
    throw <| IO.userError "Expected [--minors|--points|--coframe]"
  let base ← if coframe then importModules #[{module := `PaperSweep},
      {module := `AppendixJ.RadixMinors}, {module := `AppendixJ.RadixFinite}] {}
    else if minors then importModules #[{module := `AppendixJ.SweepMinor},
      {module := `AppendixJ.JetStill}] {}
    else if points then importModules #[{module := `AppendixJ.SweepTests},
      {module := `AppendixJ.RadixForm}] {}
    else importModules #[{module := `AppendixJ.SweepMinor}, {module := `AppendixJ.SweepTests},
      {module := `AppendixJ.JetStill}] {}
  let map ← IO.FS.readFile "paper-map.tsv"
  let mut names : Array Name := #[]
  let mut modules : Array Name := #[]
  for row in map.splitOn "\n" do
    if let name :: file :: _ := row.splitOn "\t" then
      let localPart := file == "AppendixJ/RadixRepresentatives.lean" ||
        file == "AppendixJ/RadixFinite.lean" || file.startsWith "AppendixJ/RadixGap"
      if !coframe && name.startsWith "Ericksen.AppendixJ.Radix." &&
          !(points && !localPart) && !(minors && localPart) then
        names := names.push name.toName
        let mod := ((file.dropRight 5).replace "/" ".").toName
        unless modules.contains mod do modules := modules.push mod
  if !coframe && names.isEmpty then throw <| IO.userError "No standalone declarations found"
  if coframe then
    let count := names.size
    let path ← IO.FS.readFile "integration/paper-map.tsv"
    for row in path.splitOn "\n" do
      if let name :: "integration/PaperRadix.lean" :: _ := row.splitOn "\t" then
        names := names.push name.toName
    if count == names.size then throw <| IO.userError "No integration declarations found"
    modules := modules.push `PaperRadix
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
