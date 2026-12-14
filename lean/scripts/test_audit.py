"""Two negative controls for the same ledger checker used by Audit.lean."""
from pathlib import Path
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
front, separator, _ = (root / "Audit.lean").read_text().partition('#auditLedger "results.tsv"')
if not separator:
    raise ValueError("Cannot locate the public audit call")
with tempfile.TemporaryDirectory(prefix="audit-control-", dir=root) as scratch:
    directory = Path(scratch)
    for name, prelude, expected in [
        ("unexpectedControlAxiom", "axiom unexpectedControlAxiom : False", "Unapproved axiom unexpectedControlAxiom"),
        ("MissingConditionalControl.theorem", "", "Missing declaration MissingConditionalControl.theorem"),
    ]:
        ledger = directory / "probe.tsv"
        ledger.write_text("declaration\n" + name + "\n")
        source = front + "\n" + prelude + '\n#auditLedger "' + ledger.relative_to(root).as_posix() + '"\n'
        result = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=root, input=source,
                                text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.returncode == 0 or expected not in result.stdout:
            raise SystemExit(f"Negative control failed: {name}\n{result.stdout}")
        print(f"Correctly rejected: {expected}")
