"""Emit Lean regression tests for the section indices in the registered witnesses.

Only the layouts are compared here. No polynomial multipliers are evaluated.
Run via check.sh in the publication checkout.
"""
import json
from pathlib import Path

checks = Path(__file__).resolve().parents[2] / "verification/checks"
data = checks / "cylinder-endpoints-E4/certificates"
cases = [
    ("(ordinarySection 1)", "relcert", [2, 4]),
    ("plusSection", "pluscert", [4, 15]),
    ("minusSection", "genminus", []),
    ("minusCollisionSection", "progminuscert", []),
    ("endpointFirst", "endC3", []),
    ("endpointSecond", "endC5", []),
    ("endpointThird", "endC4", []),
    ("endpointGap", "h2cert15", []),
]


def vector(values):
    return "![" + ",".join(map(str, values)) + "]"


def compare(left, right):
    print(f"example : {left} = {right} := by decide")


print("import AppendixJ\nopen Ericksen.AppendixJ")
for name, file, zero_cuts in cases:
    record = json.loads((data / (file + ".json")).read_text())
    if zero_cuts:
        # The two square lists store row multipliers only. Their zero cuts
        # are specified in replay.py rather than repeated in each JSON file.
        cuts = [(j, 0, 0) for j in zero_cuts]
        free = [j for j, _ in record]
        powers = [2] * len(free)
    else:
        cuts = [(int(j), k, sign) for j, (k, sign) in record["cuts"].items()]
        free = [j for j, _, _ in record["powers"]]
        powers = [e for _, e, _ in record["powers"]]
    solved = sorted(set(range(2, 17)) - set(free) - {j for j, _, _ in cuts})
    compare(name + ".slots.free", vector(free))
    compare(name + ".slots.solved", vector(solved))
    compare(name + ".powers", vector(powers))
    for field, (j, k, sign) in zip(["first", "second"], cuts, strict=True):
        cut = f"{name}.slots.{field}"
        compare(cut + ".left", j)
        compare(cut + ".right", k)
        compare(cut + ".sign", f"({sign})")

squares = json.loads((checks / "cylinder-collision-E3/certificates/pgsquare.json").read_text())
compare("collisionSlots.free", vector(sorted([2, 15] + [j for j, _ in squares])))
compare("collisionSlots.first.left", 4)
