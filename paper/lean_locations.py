"""Render public Lean locators from the paper's named labels and printed folios."""
from pathlib import Path
import re

def theorem_kinds(paper: Path):
    kinds = {}
    for path in paper.glob("*.tex"):
        text = path.read_text()
        for kind, key in re.findall(r"\\supportresult\{([^{}]+)\}\{([^{}]+)\}", text):
            kinds[key] = kind
        # Several statements have two labels; both refer to the same environment.
        for match in re.finditer(r"\\begin\{(lemma|theorem|proposition|remark|corollary)\}"
                                 r"(?:\[[^\n]*?\])?\s*((?:\\label\{[^{}]+\}\s*)+)", text):
            for key in re.findall(r"\\label\{([^{}]+)\}", match[2]):
                kinds[key] = match[1].capitalize()
    return kinds

def render_reference(keys, anchors, kinds):
    references = []
    for key in keys.split(" | "):
        row = anchors[key]
        number = row["number"].strip("{}")
        category = row["pdf_destination"].split(".")[0]
        if category in ("theorem", "support"):
            label = f"{kinds[key]} {number}"
        elif category in ("AMS", "equation"):
            label = f"Equation ({number})"
        elif category in ("figure", "table", "appendix"):
            label = f"{category.capitalize()} {number}"
        elif category in ("section", "subsection", "subsubsection"):
            label = f"§{number}"
        else:
            raise ValueError(f"Unknown paper destination for {key}: {category}")
        references.append(f"{label} (p. {row['page']})")
    return "; ".join(references)
