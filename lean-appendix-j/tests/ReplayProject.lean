import Lean
import Lean.Replay

open Lean

/- Reconstruct the standalone project from proof terms. Read its import
graph without preloading any declaration from the group under test.
The project ledger also checks the source module of each mapped declaration. -/

private structure Graph where
  seen : NameSet := {}
  external : Array Import := #[]
  modules : Array (Name × ModuleData) := #[]

private partial def visit (group : NameSet) (n : Name) (g : Graph) : IO Graph := do
  if g.seen.contains n then return g
  let g := {g with seen := g.seen.insert n}
  unless (`AppendixJ).isPrefixOf n && (group.isEmpty || group.contains n) do
    return {g with external := g.external.push {module := n}}
  let (md, _) ← readModuleData (← findOLean n)
  let mut result := g
  for i in md.imports do
    unless i.runtimeOnly do result ← visit group i.module result
  return {result with modules := result.modules.push (n,md)}

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mut group : NameSet := {}
  for arg in args do
    unless (`AppendixJ).isPrefixOf arg.toName do throw <| IO.userError s!"Invalid module {arg}"
    group := group.insert arg.toName
  let mut graph : Graph := {}
  if args.isEmpty then graph ← visit group `AppendixJ graph
  else
    for n in args do graph ← visit group n.toName graph
    unless graph.modules.size == args.length do throw <| IO.userError "Invalid group"
  let base ← importModules graph.external {}
  let ledger ← IO.FS.readFile "paper-map.tsv"
  let mut roots : Std.HashMap Name Name := {}
  for line in (ledger.splitOn "\n").drop 1 do
    if line.isEmpty then continue
    let name :: file :: _ := line.splitOn "\t" | throw <| IO.userError "Invalid row"
    let source := ((file.dropRight 5).replace "/" ".").toName
    unless group.isEmpty || group.contains source do continue
    let n := name.toName
    if roots.contains n || base.contains n then throw <| IO.userError s!"Duplicate {n}"
    roots := roots.insert n source
  if ledger.isEmpty then throw <| IO.userError "Empty ledger"
  let mut checked := base
  let mut count := 0
  let mut num := 0
  for (mod,md) in graph.modules do
    if (base.getModuleIdx? mod).isSome then throw <| IO.userError s!"Already imported {mod}"
    let mut decls : Std.HashMap Name ConstantInfo := {}
    for c in md.constants do
      -- Omit even compiler-generated axiom stubs. A safe proof that
      -- needed one would now fail the kernel check or the ledger check.
      if c matches .axiomInfo _ then continue
      let prior := (checked.toKernelEnv.find? c.name).isSome
      if let some expected := roots[c.name]? then
        if prior || expected != mod || c.isUnsafe || c.isPartial then
          throw <| IO.userError s!"Invalid root {c.name} in {mod}"
        count := count + 1
      unless prior do decls := decls.insert c.name c
    if num % 5 == 0 then IO.println s!"Replaying {num+1}/{graph.modules.size} {mod}"
    try
      let next ← checked.replay decls
      checked := Environment.ofKernelEnv next.toKernelEnv
    catch e => throw <| IO.userError s!"Replay failed in {mod}: {e}"
    num := num + 1
  for (n,_) in roots do
    if (checked.toKernelEnv.find? n).isNone then throw <| IO.userError s!"Missing {n}"
  unless count == roots.size do throw <| IO.userError "Incomplete ledger"
  IO.println s!"Replayed {count} mapped declarations from {num} modules."
