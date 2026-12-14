import Ericksen
import Lean

open Lean Elab Command

/- Reject packaged or transitively loaded retired modules and declarations. -/
run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames
  let delta ← IO.FS.readFile "evidence/source-changes.tsv"
  for line in (delta.splitOn "\n").drop 1 do
    let cells := line.splitOn "\t"
    if cells[1]? == some "removed" && mods.contains (cells.head!.toName) then
      throwError "Retired module loaded: {cells.head!}"
  for name in ["Ericksen.J12.excludes", "Ericksen.Plane.SixForceVertex",
      "Ericksen.Plane.six_force_dimension_ceiling", "Ericksen.Plane.forceValueIdeal",
      "Ericksen.Plane.isolated_homogeneous_section", "Ericksen.Plane.zero_twist_force_vertex",
      "Ericksen.Plane.bracket_zero_iff_force_twists"] do
    if (env.checked.get.find? name.toName).isSome then
      throwError "Retired declaration loaded: {name}"
  logInfo "No retired module or designated legacy declaration is loaded."
