import Lean
import Lean.Replay

open Lean

/- Replay the new standalone declarations after loading only their
prior dependencies. The --coframe pass imports the standalone results
and PaperRadix, then replays the new paper adapter. -/
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let coframe := args == ["--coframe"]
  unless coframe || args.isEmpty do
    throw <| IO.userError "Expected [--coframe]"
  let base ← if coframe then importModules #[{module := `PaperRadix},
      {module := `AppendixJ.PlusLines},{module := `AppendixJ.PlusFixed}] {}
    else importModules #[
      {module := `AppendixJ.PencilParameters},
      {module := `AppendixJ.PivotGraph},
      {module := `AppendixJ.RadixFinite},
      {module := `AppendixJ.RadixRepresentatives},
      {module := `AppendixJ.SweepAmbient},
      {module := `AppendixJ.SweepAngles},
      {module := `AppendixJ.SweepContact},
      {module := `AppendixJ.SweepCount},
      {module := `AppendixJ.SweepFixed},
      {module := `AppendixJ.SweepIdeal},
      {module := `AppendixJ.SweepLabels},
      {module := `AppendixJ.SweepLayout},
      {module := `AppendixJ.SweepSpecialize},
      {module := `AppendixJ.SweepWeights},
      {module := `AppendixJ.ThirdAxes},
      {module := `AppendixJ.TiltPowers},
      {module := `Mathlib.LinearAlgebra.Dual.Lemmas}] {}
  let map ← IO.FS.readFile "paper-map.tsv"
  let mut names : Array Name := #[]
  let mut modules : Array Name := #[]
  for row in map.splitOn "\n" do
    if let name :: file :: _ := row.splitOn "\t" then
      if !coframe && name.startsWith "Ericksen.AppendixJ.Plus." then
        names := names.push name.toName
        let mod := ((file.dropRight 5).replace "/" ".").toName
        unless modules.contains mod do modules := modules.push mod
  if !coframe && names.isEmpty then throw <| IO.userError "No standalone declarations found"
  if coframe then
    let count := names.size
    let path ← IO.FS.readFile "integration/paper-map.tsv"
    for row in path.splitOn "\n" do
      if let name :: "integration/PaperPlus.lean" :: _ := row.splitOn "\t" then
        names := names.push name.toName
    if count == names.size then throw <| IO.userError "No integration declarations found"
    modules := modules.push `PaperPlus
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
