"""Compare the literal right sides in the Lean theorems to the archived forms."""
import json
from pathlib import Path
import re

project = Path(__file__).resolve().parents[1]
data = project.parent / "verification/checks/cylinder-angle-relative/certificates/forms.json"
forms = json.loads(data.read_text())["forms"]
lean = (project / "AppendixJ/AngleForms.lean").read_text()
for name in ("B", "C", "k"):
    for part, expected in zip(("num", "den"), forms[name], strict=True):
        key = f"form_{name}_{part}"
        rhs = lean.split("theorem " + key + " :", 1)[1].split(" := by", 1)[0].split(" =", 1)[1]
        if re.sub(r"\s+", "", rhs) != re.sub(r"\s+", "", expected):
            raise ValueError(key + " differs from forms.json")
print("Matched all six numerators and denominators for B, C, and k to forms.json.")
