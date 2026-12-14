import Lean
import Lean.Replay

open Lean

/- Optional second check. Run with lake env lean --run tests/ReplayTransverse.lean
after the ordinary build. Load only the earlier dependencies into a fresh
environment. Read the new declarations separately and ask Lean's kernel to
recheck the proof terms without running the original tactics. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `AppendixJ.BalanceBound}, {module := `AppendixJ.BalanceMinors},
    {module := `AppendixJ.PencilLinear}, {module := `AppendixJ.PolarMotion}] {}
  let map ← IO.FS.readFile "paper-map.tsv"
  let mut names : Array Name := #[]
  let mut modules : Array Name := #[]
  for row in map.splitOn "\n" do
    if let name :: file :: _ := row.splitOn "\t" then
      if name.startsWith "Ericksen.AppendixJ.Transverse." then
        names := names.push name.toName
        let mod := ((file.dropRight 5).replace "/" ".").toName
        unless modules.contains mod do modules := modules.push mod
  if modules.isEmpty then throw <| IO.userError "No transverse modules found"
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
