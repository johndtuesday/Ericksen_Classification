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
    {module := `AppendixJ.FlashAxes},
    {module := `AppendixJ.FlashCorrections},
    {module := `AppendixJ.FlashFast},
    {module := `AppendixJ.FlashSyntax}]
  let arithmetic : Array Import := #[
    {module := `AppendixJ.ArcsLight13},
    {module := `AppendixJ.ArcsLight24},
    {module := `AppendixJ.ArcsLight41},
    {module := `AppendixJ.ArcsLight44},
    {module := `AppendixJ.ArcsMid056_0},
    {module := `AppendixJ.ArcsMid057_0},
    {module := `AppendixJ.ArcsMid097_0},
    {module := `AppendixJ.ArcsMid097_1},
    {module := `AppendixJ.ArcsMid097_2},
    {module := `AppendixJ.ArcsMid097_3},
    {module := `AppendixJ.ArcsMid097_4},
    {module := `AppendixJ.ArcsMid130_0},
    {module := `AppendixJ.ArcsMid130_1},
    {module := `AppendixJ.ArcsMid130_2},
    {module := `AppendixJ.ArcsMid130_3},
    {module := `AppendixJ.ArcsMid130_4},
    {module := `AppendixJ.ArcsMid178_0},
    {module := `AppendixJ.ArcsMid178_1},
    {module := `AppendixJ.ArcsMid178_2},
    {module := `AppendixJ.ArcsMid178_3},
    {module := `AppendixJ.ArcsMid178_4},
    {module := `AppendixJ.ArcsMid181_0},
    {module := `AppendixJ.ArcsMid181_1},
    {module := `AppendixJ.ArcsMid181_2},
    {module := `AppendixJ.ArcsMid181_3},
    {module := `AppendixJ.ArcsMid181_4},
    {module := `AppendixJ.ArcsMid182_0},
    {module := `AppendixJ.ArcsMid182_1},
    {module := `AppendixJ.ArcsMid182_2},
    {module := `AppendixJ.ArcsMid182_3},
    {module := `AppendixJ.ArcsMid182_4},
    {module := `AppendixJ.ArcsMid592_0},
    {module := `AppendixJ.ArcsMid677_0},
    {module := `AppendixJ.ArcsMid681_0},
    {module := `AppendixJ.ArcsProof156_0},
    {module := `AppendixJ.ArcsProof156_1},
    {module := `AppendixJ.ArcsProof156_2},
    {module := `AppendixJ.ArcsProof3_0},
    {module := `AppendixJ.ArcsProof3_1},
    {module := `AppendixJ.ArcsProof3_2},
    {module := `AppendixJ.ArcsProofP0_0},
    {module := `AppendixJ.ArcsProofP0_1},
    {module := `AppendixJ.ArcsProofP0_2},
    {module := `AppendixJ.ArcsProofP1_0},
    {module := `AppendixJ.ArcsProofP1_1},
    {module := `AppendixJ.ArcsProofP1_2},
    {module := `AppendixJ.ArcsProofP2_0},
    {module := `AppendixJ.ArcsProofP2_1},
    {module := `AppendixJ.ArcsProofP2_2},
    {module := `AppendixJ.ArcsProofP3_0},
    {module := `AppendixJ.ArcsProofP3_1},
    {module := `AppendixJ.ArcsProofP3_2},
    {module := `AppendixJ.ArcsProofP4_0},
    {module := `AppendixJ.ArcsProofP4_1},
    {module := `AppendixJ.ArcsProofP4_2},
    {module := `AppendixJ.ArcsProofP5_0},
    {module := `AppendixJ.ArcsProofP5_1},
    {module := `AppendixJ.ArcsProofP5_2},
    {module := `AppendixJ.ArcsProofP6_0},
    {module := `AppendixJ.ArcsProofP6_1},
    {module := `AppendixJ.ArcsProofP6_2},
    {module := `AppendixJ.ArcsProofR13},
    {module := `AppendixJ.ArcsProofR24},
    {module := `AppendixJ.ArcsProofR41},
    {module := `AppendixJ.ArcsProofR44},
    {module := `AppendixJ.ArcsProofS097_5},
    {module := `AppendixJ.ArcsProofS130_5},
    {module := `AppendixJ.ArcsProofV181_0},
    {module := `AppendixJ.ArcsProofV181_1},
    {module := `AppendixJ.ArcsProofV181_2},
    {module := `AppendixJ.ArcsProofV181_3},
    {module := `AppendixJ.ArcsProofV182_0},
    {module := `AppendixJ.ArcsProofV182_1},
    {module := `AppendixJ.ArcsProofV182_2},
    {module := `AppendixJ.ArcsProofV182_3},
    {module := `AppendixJ.ArcsView056_2},
    {module := `AppendixJ.ArcsView056_3},
    {module := `AppendixJ.ArcsView056_4},
    {module := `AppendixJ.ArcsView057_2},
    {module := `AppendixJ.ArcsView057_3},
    {module := `AppendixJ.ArcsView057_4},
    {module := `AppendixJ.ArcsView592_2},
    {module := `AppendixJ.ArcsView592_3},
    {module := `AppendixJ.ArcsView592_4},
    {module := `AppendixJ.ArcsView677_2},
    {module := `AppendixJ.ArcsView677_3},
    {module := `AppendixJ.ArcsView677_4},
    {module := `AppendixJ.ArcsView681_2},
    {module := `AppendixJ.ArcsView681_3},
    {module := `AppendixJ.ArcsView681_4}]
  let base ← importModules (if skip then prior ++ arithmetic else prior) {}
  let map ← IO.FS.readFile "paper-map.tsv"
  let mut names : Array Name := #[]
  let mut modules : Array Name := #[]
  for row in map.splitOn "\n" do
    if let name :: file :: _ := row.splitOn "\t" then
      if name.startsWith "Ericksen.AppendixJ.ArcJet." then
        if skip && base.contains name.toName then continue
        names := names.push name.toName
        let mod := ((file.dropRight 5).replace "/" ".").toName
        unless modules.contains mod do modules := modules.push mod
  if names.isEmpty then throw <| IO.userError "No arc declarations found"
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
