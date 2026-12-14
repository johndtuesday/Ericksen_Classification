"""Check the release's source and public ledger without trusting an old umbrella."""
import csv
from graphlib import TopologicalSorter
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]
modules = {"Ericksen." + p.stem: p for p in (root / "Ericksen").glob("*.lean")}
modules["Ericksen"] = root / "Ericksen.lean"

def table(path):
    with path.open(encoding="utf-8", newline="") as data:
        return list(csv.DictReader(data, delimiter="\t"))

def uncomment(source):
    pieces = []
    depth = 0
    for token in re.split(r"(/-|-/|\n)", source):
        if token == "/-":
            depth += 1
        elif token == "-/" and depth:
            depth -= 1
        elif not depth:
            pieces.append(token)
    if depth:
        raise ValueError("Unclosed block comment")
    return "\n".join(line.partition("--")[0] for line in "".join(pieces).splitlines())

imports = {}
for name, path in modules.items():
    body = uncomment(path.read_text())
    dependencies = {word for line in body.splitlines() if line.strip().startswith("import ")
                    for word in line.split()[1:] if word == "Ericksen" or word.startswith("Ericksen.")}
    if missing := dependencies - modules.keys():
        raise ValueError(f"{name} has missing import(s) {sorted(missing)}")
    if re.search(r"(?m)^\s*(?:(?:private|protected|noncomputable)\s+)*axiom\b|\b(?:sorryAx|sorry|admit|native_decide)\b", body):
        raise ValueError(f"{name} contains a proof placeholder, new axiom or native decision")
    imports[name] = dependencies

tuple(TopologicalSorter(imports).static_order())
seen = set()
todo = ["Ericksen"]
while todo:
    module = todo.pop()
    if module not in seen:
        seen.add(module)
        todo.extend(imports[module] - seen)
if seen != set(modules):
    raise ValueError(f"Unreachable production modules: {sorted(modules.keys() - seen)}")

changes = table(root / "evidence/source-changes.tsv")
retired = {r["module"] for r in changes if r["operation"] == "removed"}
if overlap := modules.keys() & retired:
    raise ValueError(f"Retired module(s) present: {sorted(overlap)}")

ledger = table(root / "results.tsv")
paper = table(root.parent / "paper-lean-map.tsv")
exports = {r["declaration"]: r["module"] for r in ledger}
if len(exports) != len(ledger) or set(exports.values()) - modules.keys():
    raise ValueError("Duplicate declaration or missing ledger module")
if len(paper) != len(exports) or exports != {r["declaration"]: r["module"] for r in paper}:
    raise ValueError("Public ledger and paper map disagree")
required = {"Ericksen.Variable.finite_incompressible_classification", "Ericksen.Variable.orderedSpectralDimensionBound",
            "Ericksen.Variable.analyticConstraintInterior",
            "Ericksen.Variable.finite_universal_of_listed_germ"}
for name in required:
    if name not in exports:
        raise ValueError(f"Missing required public export: {name}")
print(f"{len(seen)-1} production modules plus the umbrella; {len(retired)} removed module paths absent; "
      f"{len(exports)} unique mapped declarations; graph closed and acyclic.")
