"""Compare the two Lean row/column selections with the external tangent replay."""
import ast
import re
import sys
from pathlib import Path

source = (Path(__file__).resolve().parents[1] / "AppendixJ/HeisenbergMinors.lean").read_text()
module = ast.parse(Path(sys.argv[1]).read_text())
for branch in ("Ordinary", "Progression"):
    selection, = [ast.literal_eval(stmt.value) for stmt in module.body if isinstance(stmt, ast.Assign)
                  and any(isinstance(t, ast.Name) and t.id == branch.upper() for t in stmt.targets)]
    rows = re.search(rf"def heisenberg{branch}Rows\b[^!]+!\[([0-9, ]+)\]", source)[1]
    columns = re.search(rf"def heisenberg{branch}Columns\b[^!]+!\[([0-9, ]+)\] !\[([0-9, ]+)\]", source)
    row_ids, pivot, free = [list(map(int, group.split(","))) for group in (rows, *columns.groups())]
    if [row_ids, pivot] != selection or sorted(pivot + free) != list(range(17)):
        raise SystemExit(f"{branch} Jacobian indices differ from the certificate")
print("Both selections match all 14 rows and pivot columns of the tangent replay.")
