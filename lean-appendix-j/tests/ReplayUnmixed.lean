import Lean
import Lean.Replay

open Lean

/- Import just the older dependencies and reconstruct the new declarations
from their proof terms. No Unmix module is in the initial environment. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[
    {module := `AppendixJ.EndptEntry},
    {module := `AppendixJ.EndptParameters},
    {module := `AppendixJ.EndptRaw},
    {module := `AppendixJ.EndptSections},
    {module := `AppendixJ.EndptSeeds},
    {module := `AppendixJ.EndptSpecial},
    {module := `AppendixJ.ExactEvaluation},
    {module := `AppendixJ.JetComponents},
    {module := `AppendixJ.MinusRadial},
    {module := `AppendixJ.MinusSeed},
    {module := `AppendixJ.MinusTerminal},
    {module := `AppendixJ.NormalEnd},
    {module := `AppendixJ.NormalForcing},
    {module := `AppendixJ.QuadPass},
    {module := `AppendixJ.QuadTerminal},
    {module := `AppendixJ.SweepLabels}] {}
  let map ← IO.FS.readFile "paper-map.tsv"
  let mut names : Array Name := #[]
  let mut modules : Array Name := #[]
  modules := modules.push `AppendixJ.UnmixRing
  for row in map.splitOn "\n" do
    if let name :: file :: _ := row.splitOn "\t" then
      if name.startsWith "Ericksen.AppendixJ.Unmixed." then
        names := names.push name.toName
        let mod := ((file.dropRight 5).replace "/" ".").toName
        unless modules.contains mod do modules := modules.push mod
  if names.isEmpty then throw <| IO.userError "No unmixed declarations found"
  -- Different modules can generate the same local matcher name.
  -- Replay each module against precisely the kernel environment built
  -- so far. This gives private helpers their own elaborator name table.
  let mut pending := #[]
  for mod in modules do
    if (base.getModuleIdx? mod).isSome then throw <| IO.userError s!"Already imported {mod}"
    let (data, _) ← readModuleData (← findOLean mod)
    pending := pending.push (mod, data)
  let mut checked := base
  let mut done : Array Name := #[]
  for _ in [:modules.size] do
    if pending.isEmpty then break
    let mut blocked := #[]
    for (mod, data) in pending do
      if data.imports.any (fun i => modules.contains i.module && !done.contains i.module) then
        blocked := blocked.push (mod, data)
        continue
      let mut decls : Std.HashMap Name ConstantInfo := {}
      for c in data.constants do
        if names.contains c.name then
          if (checked.toKernelEnv.find? c.name).isSome then throw <| IO.userError s!"Duplicate declaration {c.name}"
          if c.isUnsafe || c.isPartial || c matches .axiomInfo _ then
            throw <| IO.userError s!"Ineligible declaration {c.name}"
        unless (checked.toKernelEnv.find? c.name).isSome do decls := decls.insert c.name c
      let next ← checked.replay decls
      checked := Environment.ofKernelEnv next.toKernelEnv
      done := done.push mod
    if blocked.size == pending.size then throw <| IO.userError "Unresolved imports"
    pending := blocked
  unless done.size == modules.size do throw <| IO.userError "Incomplete replay"
  for n in names do
    if base.contains n || (checked.toKernelEnv.find? n).isNone then throw <| IO.userError s!"Replay missed {n}"
  IO.println s!"Kernel replay passed for {names.size} mapped declarations in {modules.size} modules."
