import Lean
import Lean.Replay

open Lean

/- Replay the new standalone declarations after loading only their
prior dependencies. The --coframe pass imports the standalone results
and PaperPlus, then replays the new paper adapter. -/
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let coframe := args == ["--coframe"]
  unless coframe || args.isEmpty do
    throw <| IO.userError "Expected [--coframe]"
  let base ← if coframe then importModules #[{module := `PaperPlus},
      {module := `AppendixJ.MinusTasks}] {}
    else importModules #[
      {module := `AppendixJ.CertifiedNormals},
      {module := `AppendixJ.NormalFlow},
      {module := `AppendixJ.NormalForcing},
      {module := `AppendixJ.NormalSeed},
      {module := `AppendixJ.NormalSix},
      {module := `AppendixJ.NormalValues},
      {module := `AppendixJ.PencilChart},
      {module := `AppendixJ.PencilLinear},
      {module := `AppendixJ.PlusFixed},
      {module := `AppendixJ.QuadExtra},
      {module := `AppendixJ.QuadOrigin},
      {module := `AppendixJ.QuadPass},
      {module := `AppendixJ.QuadTaylor},
      {module := `AppendixJ.RelativePolynomial},
      {module := `AppendixJ.SectionLayouts},
      {module := `AppendixJ.SectionRows},
      {module := `AppendixJ.SweepIdeal},
      {module := `AppendixJ.ThirdRanks},
      {module := `Mathlib.RingTheory.MvPolynomial.Homogeneous}] {}
  let map ← IO.FS.readFile "paper-map.tsv"
  let mut names : Array Name := #[]
  let mut modules : Array Name := #[]
  for row in map.splitOn "\n" do
    if let name :: file :: _ := row.splitOn "\t" then
      if !coframe && name.startsWith "Ericksen.AppendixJ.Minus." then
        names := names.push name.toName
        let mod := ((file.dropRight 5).replace "/" ".").toName
        unless modules.contains mod do modules := modules.push mod
  if !coframe && names.isEmpty then throw <| IO.userError "No standalone declarations found"
  if coframe then
    let count := names.size
    let path ← IO.FS.readFile "integration/paper-map.tsv"
    for row in path.splitOn "\n" do
      if let name :: "integration/PaperMinus.lean" :: _ := row.splitOn "\t" then
        names := names.push name.toName
    if count == names.size then throw <| IO.userError "No integration declarations found"
    modules := modules.push `PaperMinus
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
