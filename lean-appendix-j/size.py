"""Count the Appendix J source distributed in this checkout and check the stage history."""
import csv
from pathlib import Path

root = Path(__file__).resolve().parent


def counts(base):
    core = sorted((base / "AppendixJ").glob("*.lean"))
    adapter = sorted(p for p in (base / "integration").glob("*.lean") if p.name != "Audit.lean")
    support = sorted(base.glob("*.lean")) + sorted((base / "tests").glob("*.lean"))
    support.append(base / "integration/Audit.lean")

    def mapped(path):
        with path.open(encoding="utf-8") as stream:
            return list(csv.DictReader(stream, delimiter="\t"))

    def lines(files):
        return sum(len(path.read_bytes().splitlines()) for path in files)

    primary = mapped(base / "paper-map.tsv")
    integration = mapped(base / "integration/paper-map.tsv")
    return {
        "core_theorems": sum(row["kind"] == "theorem" for row in primary),
        "integration_theorems": sum(row["kind"] == "theorem" for row in integration),
        "core_declarations": len(primary),
        "integration_declarations": len(integration),
        "core_lines": lines(core),
        "integration_lines": lines(adapter),
        "support_lines": lines(support),
        "total_lines": lines(core + adapter + support),
    }


if __name__ == "__main__":
    current = counts(root)
    with (root / "evidence/growth.tsv").open(encoding="utf-8") as stream:
        history = list(csv.DictReader(stream, delimiter="\t"))
    latest = history[-1]
    for name, value in current.items():
        if int(latest[name]) != value:
            raise SystemExit(f"{name} is {value}, stage {latest['stage']} records {latest[name]}")
        print(f"{name}\t{value}")
