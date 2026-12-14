import Lean
import Lean.Replay

open Lean

/- Default: reconstruct all new declarations from just the older imports.
With --after-arithmetic, start with the already kernel-checked comparisons
and their dependencies, then reconstruct the remaining modules. -/
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  unless args.isEmpty || args == ["--after-arithmetic"] do
    throw <| IO.userError "Expected no arguments or --after-arithmetic"
  let skip := !args.isEmpty
  let prior : Array Import := #[
    {module := `AppendixJ.ArcsFinish},
    {module := `AppendixJ.ArcsRapid},
    {module := `AppendixJ.ArcsTree178},
    {module := `AppendixJ.ArcsTree56},
    {module := `AppendixJ.ArcsTree57},
    {module := `AppendixJ.ArcsTree592},
    {module := `AppendixJ.ArcsTree677},
    {module := `AppendixJ.ArcsTree681},
    {module := `AppendixJ.AxialBound},
    {module := `AppendixJ.ExactTasks},
    {module := `AppendixJ.FlashSyntax},
    {module := `AppendixJ.JetBound},
    {module := `AppendixJ.RadixMinors},
    {module := `AppendixJ.UnmixSections}]
  let arithmetic : Array Import := #[
    {module := `AppendixJ.ClaspProofC056},
    {module := `AppendixJ.ClaspProofC057},
    {module := `AppendixJ.ClaspProofC178},
    {module := `AppendixJ.ClaspProofC592},
    {module := `AppendixJ.ClaspProofC677},
    {module := `AppendixJ.ClaspProofC681},
    {module := `AppendixJ.ClaspProofNodes01},
    {module := `AppendixJ.ClaspProofNodes02},
    {module := `AppendixJ.ClaspProofNodes03},
    {module := `AppendixJ.ClaspProofNodes04},
    {module := `AppendixJ.ClaspProofNodes05},
    {module := `AppendixJ.ClaspProofNodes06},
    {module := `AppendixJ.ClaspProofNodes07},
    {module := `AppendixJ.ClaspProofNodes08},
    {module := `AppendixJ.ClaspProofNodes09},
    {module := `AppendixJ.ClaspProofNodes10},
    {module := `AppendixJ.ClaspProofNodes11},
    {module := `AppendixJ.ClaspProofNodes12},
    {module := `AppendixJ.ClaspProofNodes13},
    {module := `AppendixJ.ClaspProofNodes14},
    {module := `AppendixJ.ClaspProofNodes15},
    {module := `AppendixJ.ClaspProofNodes16},
    {module := `AppendixJ.ClaspProofNodes17},
    {module := `AppendixJ.ClaspProofNodes18},
    {module := `AppendixJ.ClaspProofNodes19},
    {module := `AppendixJ.ClaspProofNodes20},
    {module := `AppendixJ.ClaspProofNodes21},
    {module := `AppendixJ.ClaspProofNodes22},
    {module := `AppendixJ.ClaspProofNodes23},
    {module := `AppendixJ.ClaspProofNodes24},
    {module := `AppendixJ.ClaspProofNodes25},
    {module := `AppendixJ.ClaspProofNodes26},
    {module := `AppendixJ.ClaspProofNodes27},
    {module := `AppendixJ.ClaspProofNodes28},
    {module := `AppendixJ.ClaspProofNodes29},
    {module := `AppendixJ.ClaspProofNodes30},
    {module := `AppendixJ.ClaspProofNodes31},
    {module := `AppendixJ.ClaspProofQ056},
    {module := `AppendixJ.ClaspProofQ057},
    {module := `AppendixJ.ClaspProofQ592},
    {module := `AppendixJ.ClaspProofQ677},
    {module := `AppendixJ.ClaspProofQ681}]
  let base ← importModules (if skip then prior ++ arithmetic else prior) {}
  let map ← IO.FS.readFile "paper-map.tsv"
  let mut names : Array Name := #[]
  let mut modules : Array Name := #[]
  for row in map.splitOn "\n" do
    if let name :: file :: _ := row.splitOn "\t" then
      if name.startsWith "Ericksen.AppendixJ.Contact." then
        if skip && base.contains name.toName then continue
        names := names.push name.toName
        let mod := ((file.dropRight 5).replace "/" ".").toName
        unless modules.contains mod do modules := modules.push mod
  if names.isEmpty then throw <| IO.userError "No contact declarations found"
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
