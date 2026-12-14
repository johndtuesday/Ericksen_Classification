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
    {module := `AppendixJ.AxialDirection},
    {module := `AppendixJ.AxialPaths},
    {module := `AppendixJ.NormalEuler}]
  let arithmetic : Array Import := #[
    {module := `AppendixJ.FlashBase0},
    {module := `AppendixJ.FlashBase1},
    {module := `AppendixJ.FlashBase2},
    {module := `AppendixJ.FlashBase3},
    {module := `AppendixJ.FlashBase4},
    {module := `AppendixJ.FlashBase5},
    {module := `AppendixJ.FlashBase6},
    {module := `AppendixJ.FlashTest113Band01},
    {module := `AppendixJ.FlashTest113Band02},
    {module := `AppendixJ.FlashTest113Band12},
    {module := `AppendixJ.FlashTest113_0},
    {module := `AppendixJ.FlashTest113_2},
    {module := `AppendixJ.FlashTest156_0},
    {module := `AppendixJ.FlashTest156_1},
    {module := `AppendixJ.FlashTest156_2},
    {module := `AppendixJ.FlashTest298_0},
    {module := `AppendixJ.FlashTest298_2},
    {module := `AppendixJ.FlashTest32_0},
    {module := `AppendixJ.FlashTest32_1},
    {module := `AppendixJ.FlashTest32_2},
    {module := `AppendixJ.FlashTest3_0},
    {module := `AppendixJ.FlashTest3_1},
    {module := `AppendixJ.FlashTest3_2},
    {module := `AppendixJ.FlashTest53_0},
    {module := `AppendixJ.FlashTest53_1},
    {module := `AppendixJ.FlashTest53_2},
    {module := `AppendixJ.FlashTest80_0},
    {module := `AppendixJ.FlashTest80_1},
    {module := `AppendixJ.FlashTest80_2},
    {module := `AppendixJ.FlashTestPart01},
    {module := `AppendixJ.FlashTestPart02},
    {module := `AppendixJ.FlashTestPart12}]
  let base ← importModules (if skip then prior ++ arithmetic else prior) {}
  let map ← IO.FS.readFile "paper-map.tsv"
  let mut names : Array Name := #[]
  let mut modules : Array Name := #[]
  for row in map.splitOn "\n" do
    if let name :: file :: _ := row.splitOn "\t" then
      if name.startsWith "Ericksen.AppendixJ.Collision." then
        if skip && base.contains name.toName then continue
        names := names.push name.toName
        let mod := ((file.dropRight 5).replace "/" ".").toName
        unless modules.contains mod do modules := modules.push mod
  if names.isEmpty then throw <| IO.userError "No collision declarations found"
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
