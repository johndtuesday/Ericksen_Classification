"""Update the current TSV locators from a clean paper/build.py build (ERICKSEN_QA_DIR)."""
import argparse
import csv
import re
from pathlib import Path
import fitz
from lean_locations import render_reference, theorem_kinds

here = Path(__file__).resolve().parent
root = here.parent


def read(path):
    with path.open(encoding="utf-8") as handle:
        return list(csv.DictReader(handle, delimiter="\t"))


def write(path, rows):
    with path.open("w", encoding="utf-8", newline="") as handle:
        table = csv.DictWriter(handle, fieldnames=list(rows[0]), delimiter="\t", lineterminator="\n")
        table.writeheader()
        table.writerows(rows)


def groups(line):
    fields = []
    depth = 0
    for i, char in enumerate(line):
        if char == "{":
            if depth == 0:
                start = i + 1
            depth += 1
        elif char == "}":
            depth -= 1
            if depth == 0:
                fields.append(line[start:i])
    assert depth == 0
    return fields


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("aux", type=Path, help="Path to Universal_Deformations.aux")
    parser.add_argument("--paper-only", action="store_true",
                        help="Refresh manuscript locators without changing a Lean concordance.")
    args = parser.parse_args()
    aux = args.aux
    labels = {}
    for line in aux.read_text(encoding="utf-8").splitlines():
        if line.startswith(r"\newlabel{"):
            key, fields = groups(line)
            labels[key] = groups(fields)[:4]
    with fitz.open(root / "paper/Universal_Deformations.pdf") as pdf:
        names = pdf.resolve_names()
        folios = [page.get_label() or str(page.number + 1) for page in pdf]
    anchors = []
    for key, (number, tex_page, _, dest) in labels.items():
        anchors.append(dict(label=key, number=number, page=folios[names[dest]["page"]],
                            pdf_destination=dest, aux_page=tex_page))
    plates = read(here / "roadmaps/pages.tsv")
    for row in plates:
        row["page"] = folios[names["road:" + row["key"]]["page"]]
    if not args.paper_only:
        indexed = {row["label"]: row for row in anchors}
        kinds = theorem_kinds(here)
        maps = [root / "paper-lean-map.tsv", root / "lean-appendix-j/paper-map.tsv",
                root / "lean-appendix-j/integration/paper-map.tsv"]
        for path in maps:
            mapping = read(path)
            for row in mapping:
                keys = row["tex_anchors"]
                row["pdf_destinations"] = " | ".join(indexed[k]["pdf_destination"] for k in keys.split(" | "))
                row["paper_reference"] = render_reference(keys, indexed, kinds)
            write(path, mapping)
    write(here / "anchors.tsv", anchors)
    write(here / "roadmaps/pages.tsv", plates)


if __name__ == "__main__":
    main()
