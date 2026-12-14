"""Send each standalone module to Lean's kernel in bounded groups, in import order."""
from pathlib import Path
import argparse
import csv
import re
import subprocess

root = Path(__file__).resolve().parents[1]
order = []
active = set()


def visit(module):
    if module in order:
        return
    if module in active:
        raise ValueError(f"Cyclic import at {module}")
    active.add(module)
    source = root.joinpath(*module.split(".")).with_suffix(".lean")
    for name in re.findall(r"^import (AppendixJ\.[\w.]+)", source.read_text(), re.M):
        visit(name)
    active.remove(module)
    order.append(module)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--first", type=int, default=1, help="First module, numbered from one")
    parser.add_argument("--last", type=int, help="Last module, inclusive (default: the umbrella)")
    parser.add_argument("--batch", type=int, default=1, help="Maximum modules per Lean invocation")
    args = parser.parse_args()
    visit("AppendixJ")
    expected = {"AppendixJ." + p.stem for p in (root / "AppendixJ").glob("*.lean")}
    if set(order) != expected | {"AppendixJ"}:
        raise ValueError("The umbrella and source directory disagree")
    last = len(order) if args.last is None else args.last
    if not 1 <= args.first <= last <= len(order) or args.batch < 1:
        parser.error("Invalid module range")
    with (root / "paper-map.tsv").open(encoding="utf-8") as file:
        rows = list(csv.DictReader(file, delimiter="\t"))
    names = {row["declaration"] for row in rows}
    sources = [row["source"][:-5].replace("/", ".") for row in rows]
    if len(names) != len(rows) or not set(sources) <= expected:
        raise ValueError("Invalid declaration map")
    count = 0
    for k in range(args.first - 1, last, args.batch):
        group = order[k:min(k + args.batch, last)]
        print(f"Modules {k + 1} to {k + len(group)} of {len(order)}", flush=True)
        subprocess.run(["lean", "-s", "131072", "--run", "tests/ReplayProject.lean", *group],
                       check=True, cwd=root)
        count += sum(m in group for m in sources)
    print(f"Replayed {count} mapped declarations in modules {args.first} to {last}.")


if __name__ == "__main__":
    main()
