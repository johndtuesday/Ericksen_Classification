"""Verify the distributed manuscript, physical guide positions, and Lean concordance."""
import argparse
import csv
import json
import re
from pathlib import Path

import fitz
from lean_locations import render_reference, theorem_kinds

paper = Path(__file__).resolve().parent
root = paper.parent


def read(path):
    with path.open(encoding="utf-8", newline="") as handle:
        return list(csv.DictReader(handle, delimiter="\t"))


def body(page):
    return sorted((b for b in page.get_text("blocks") if 47 < b[1] < 744), key=lambda b: b[1])


def outer_frame(page):
    return [d["rect"] for d in page.get_drawings() if d["type"] == "f"
            and d["fill"] == (1, 1, 1) and d["rect"].width > 460 and d["rect"].height > 80]


def check_statement_fonts(pdf, names, anchors):
    """Check the opening prose at every theorem-like destination in the rendered paper."""
    checked = set()
    for key, kind in theorem_kinds(paper).items():
        dest = anchors[key]["pdf_destination"]
        if kind.lower() == "remark" or dest in checked:
            continue
        location = names[dest]
        page = pdf[location["page"]]
        top = (fitz.Point(location["to"]) * page.transformation_matrix).y
        spans = [span for block in page.get_text("dict")["blocks"] for line in block.get("lines", [])
                 for span in line["spans"] if top - 1 <= span["origin"][1] <= top + 55]
        heading = f"{kind} {anchors[key]['number'].strip('{}')}"
        start = next(i for i, span in enumerate(spans)
                     if span["text"].strip().rstrip(".") == heading and "Bold" in span["font"])
        stop = next(i for i in range(start, len(spans))
                    if "Bold" in spans[i]["font"] and spans[i]["text"].rstrip().endswith("."))
        first = next(span for span in spans[stop+1:] if "Roman" in span["font"]
                     and re.search(r"[A-Za-z]", span["text"]))
        assert "Italic" in first["font"], (heading, first["text"], first["font"])
        checked.add(dest)
    print(f"Italic statement openings verified at {len(checked)} distinct theorem, lemma, "
          "proposition and corollary destinations.")


def check_j_branches(page):
    """Check the sizes and connectors of the three geometric alternatives in the PDF."""
    headings = ["Spatially constant states", "Stationary ray", "Moving curve"]
    drawings = page.get_drawings()
    boxes = [d["rect"] for d in drawings if d["type"] == "fs" and d["fill"] == (1, 1, 1)
             and 90 < d["rect"].width < 170 and d["rect"].height > 20]
    boxes.sort(key=lambda box: box.x0)
    assert len(boxes) == 3
    for box, heading in zip(boxes, headings, strict=True):
        assert any(box.contains(hit) for hit in page.search_for(heading)), heading
        assert max(abs(box.width-boxes[0].width), abs(box.y0-boxes[0].y0),
                   abs(box.y1-boxes[0].y1)) < .1, heading
    upper = page.search_for("Minimal invariant projective subset")[0]
    lower = page.search_for("Forced complex cylinder incidence")[0]
    stems = [d["rect"] for d in drawings if d["type"] == "s" and d["rect"].width < .1
             and d["rect"].height > 1]
    for above, below, branches in [(upper.y1, boxes[0].y0, boxes), (boxes[0].y1, lower.y0, boxes[1:2])]:
        actual = sorted(r.x0 for r in stems if above < r.y0 and r.y1 < below)
        expected = [(r.x0+r.x1)/2 for r in branches]
        assert len(actual) == len(expected) and all(abs(a-b) < .1 for a, b in zip(actual, expected))
        for x in actual:
            assert any(d["type"] == "fs" and 1 < d["rect"].width < 5 and
                       abs((d["rect"].x0+d["rect"].x1)/2-x) < .1 and
                       above < d["rect"].y0 < d["rect"].y1 < below for d in drawings)


def check(paper_only=False):
    with fitz.open(paper / "Universal_Deformations.pdf") as pdf:
        names = pdf.resolve_names()
        folios = [page.get_label() or str(page.number + 1) for page in pdf]
        anchors = {r["label"]: r for r in read(paper / "anchors.tsv")}
        assert anchors and all(row["pdf_destination"] in names for row in anchors.values())
        def page_at(label):
            return names[anchors[label]["pdf_destination"]]["page"]
        for key, row in anchors.items():
            assert row["page"] == folios[page_at(key)], key
        for upper, lower, following in [
            ("fig:case-tree", "tab:road", "sec:literature"),
            ("tab:jobs", "tab:contracts", None),
        ]:
            idx = page_at(upper)
            assert idx == page_at(lower)
            if following:
                assert page_at("intro:read") < idx == page_at(following) - 1
            first = names[anchors[upper]["pdf_destination"]]
            second = names[anchors[lower]["pdf_destination"]]
            assert first["to"][1] > second["to"][1], (upper, lower)
        check_statement_fonts(pdf, names, anchors)
        check_j_branches(pdf[names["road:J"]["page"]])
        operators = pdf[page_at("tab:operators")]
        top, = operators.search_for("Geometric input")
        caption, = operators.search_for(f"Table {anchors['tab:operators']['number']}:")
        last = max(block[3] for block in body(operators))
        assert top.y0 < 85 or (caption.y0 > 680 and last - caption.y1 < 22), "Table of operators must sit at a page edge"

        pressure_page = page_at("tab:pressures")
        stress_page = page_at("eq:stress")
        assert pressure_page >= stress_page, "Pressure table precedes the stress equation"
        if pressure_page == stress_page:
            page = pdf[pressure_page]
            # The display tag is flush right. The prose also cites this equation.
            tags = page.search_for(f"({anchors['eq:stress']['number']})")
            equation = max(tags, key=lambda rect: rect.x1)
            header, = page.search_for("Determination")
            assert equation.y1 < header.y0, "Pressure table precedes the stress equation on the page"
        guides = {r["key"]: r for r in read(paper / "roadmaps/pages.tsv")}
        assert set(guides) == set("ABCDEFGHIJK") | {"cones", "part-v", "geometry", "concluding"}
        for key, row in guides.items():
            idx = names["road:" + key]["page"]
            assert folios[idx] == row["page"], key
            if key == "cones":
                continue
            if key == "concluding":
                assert body(pdf[idx])[0][4].splitlines()[0] == row["title"]
                assert pdf[idx - 1].search_for("Concluding Remarks from the Human Author")
                assert idx - 2 == page_at("tab:contracts")
                continue
            start = page_at(row["section_label"])
            frames = outer_frame(pdf[idx])
            assert len(frames) == 1, key
            frame = frames[0]
            if key == "geometry":
                assert idx == start and 710 < frame.y1 < 732, key
            else:
                assert idx == start + 1 and 66 < frame.y0 < 73, key
                assert body(pdf[idx])[0][4].splitlines()[0] == row["title"], key
        part = page_at("part:two")
        assert pdf[part].search_for("Reading a local chart.")
        assert names["road:cones"]["page"] == part + 2
        for key in ("part-v", "cones", "A"):
            pg = pdf[names["road:" + key]["page"]]
            frame, = outer_frame(pg)
            assert all(b[1] >= frame.y0 - 2 and b[3] <= frame.y1 + 2 for b in body(pg)), key
        a = page_at("app:calculus")
        assert page_at("app:surface") == a and pdf[a].search_for("Conclusion for the classification.")
        assert pdf[page_at("app:mult")].search_for("Lemma C.1")
        combined = pdf[page_at("module:geometry")]
        for phrase in ("Detailed guide to Appendices G–J", "Appendix G gives a generator",
                       "Appendix G.", "Appendix H.", "Appendix I.", "Appendix J."):
            assert combined.search_for(phrase), phrase
        assert {key for key in names if re.fullmatch(r"appendix\.[A-Z]", key)} == {
            f"appendix.{letter}" for letter in "ABCDEFGHIJK"}
        assert all(key not in anchors for key in ("part:three", "tab:hom-return"))
        assert "road:algebra" not in names
        e = pdf[names["road:E"]["page"]]
        order = ["Constant shear reading", "Transverse lapse control", "Common leafwise Killing field",
                 "Common Euclidean Killing field", "Paired orbit-length Hessians"]
        heights = [e.search_for(title)[0].y0 for title in order]
        assert heights == sorted(heights)
        links = 0
        for page in pdf:
            text = " ".join(page.get_text().split())
            assert "??" not in text, page.number
            # The author describes two superseded appendices in the preface.
            if page.get_label().islower():
                text = re.sub(r"what was then Appendix [LM]|the former Appendix L|"
                              r"did the argument in Appendix M need", "", text)
            assert not re.search(r"\bAppendi(?:x|ces)\s+[LMN]\b|\b[LMN]\.S\d+\b", text), page.number
            for link in page.get_links():
                if "nameddest" in link:
                    assert names[link["nameddest"]]["page"] == link["page"]
                    links += 1
        if paper_only:
            print(f"{len(pdf)} pages, {len(guides)} guides, {len(anchors)} labels, "
                  f"and {links} internal links verified.")
            return
        jobs = {entry["id"] for entry in json.loads((root / "verification/registry.json").read_text())["jobs"]}
        table = (paper / "verification-tables.tex").read_text().replace(r"\allowbreak{}", "")
        assert set(re.findall(r"\\texttt\{([^{}]+)\}", table)) == jobs
        for path in [*paper.glob("*.tex"), *(paper / "roadmaps").glob("*.tex")]:
            source = path.read_text().replace(r"\allowbreak{}", "")
            for item in re.findall(r"\\(?:texttt|nolinkurl)\{([^{}]+)\}", source):
                if item.startswith("python "):
                    assert (root / item.split()[1]).is_file(), item
                elif "/" in item or item.endswith(".tsv"):
                    assert (root / item).exists(), item
                elif "-" in item:
                    assert item in jobs, item
                elif item == "FiniteClassificationAssembly":
                    assert (root / "lean/Ericksen" / (item + ".lean")).is_file()
            for key in re.findall(r"verification/run\.py --only ([\w-]+)", source):
                assert key in jobs, key

        ledger = {row["declaration"]: row for row in read(root / "lean/results.tsv")}
        records = read(root / "paper-lean-map.tsv")
        assert len(records) == len(ledger) == 9430
        assert {row["declaration"] for row in records} == set(ledger)
        kinds = theorem_kinds(paper)
        for row in records:
            decl = ledger[row["declaration"]]
            assert row["module"] == decl["module"] and row["claim_ids"] == decl["claim_ids"]
            keys = row["tex_anchors"].split(" | ")
            dest = [anchors[k]["pdf_destination"] for k in keys]
            assert row["paper_reference"] == render_reference(row["tex_anchors"], anchors, kinds), row["declaration"]
            assert dest == row["pdf_destinations"].split(" | ")
            pages = [folios[names[k]["page"]] for k in dest]
            assert pages == re.findall(r"\(p\. (\d+)\)", row["paper_reference"])
        appendix = root / "lean-appendix-j"
        for directory, index in [(appendix / "AppendixJ", appendix / "paper-map.tsv"),
                                 (appendix / "integration", appendix / "integration/paper-map.tsv")]:
            expected = {}
            for src in directory.glob("*.lean"):
                if src == appendix / "integration/Audit.lean":
                    continue
                source = src.read_text()
                # Track named namespaces, including the operations on Radix.Form.
                # Anonymous sections end on a bare "end" and do not change the prefix.
                namespaces = []
                for kind, short in re.findall(r"^(?:@\[simp\] )?(?:noncomputable )?"
                                              r"(namespace|end|theorem|def|structure|inductive) ([\w.]+)",
                                              source, re.M):
                    if kind == "namespace":
                        namespaces.append(short)
                    elif kind == "end":
                        if namespaces and namespaces[-1] == short:
                            namespaces.pop()
                    else:
                        name = ".".join([*namespaces, short])
                        assert name not in expected, name
                        expected[name] = (src.relative_to(appendix).as_posix(), kind)
                assert not namespaces, src
            stage = read(index)
            assert len(stage) == len(expected)
            assert {r["declaration"]: (r["source"], r["kind"]) for r in stage} == expected
            for row in stage:
                assert row["paper_reference"] == render_reference(row["tex_anchors"], anchors, kinds)
                assert row["pdf_destinations"].split(" | ") == [
                    anchors[k]["pdf_destination"] for k in row["tex_anchors"].split(" | ")]
        all_keys = {k for row in records + read(appendix / "paper-map.tsv") +
                    read(appendix / "integration/paper-map.tsv") for k in row["tex_anchors"].split(" | ")}
        for key in all_keys:
            label = render_reference(key, anchors, kinds).split(" (p. ")[0]
            printed = label.removeprefix("§").removeprefix("Equation ")
            text = " ".join(pdf[page_at(key)].get_text().split())
            assert printed in text, (key, printed, anchors[key]["page"])
        # Appendix K describes proof scope. The project guides give the detailed counts.
        record_text = " ".join(" ".join(pg.get_text().split()) for pg in
                               list(pdf)[page_at("app:code"):page_at("tab:contracts")+1])
        assert f"{len(jobs)} computations" in record_text
        assert "Morrey" in record_text and "when the strain invariants vary" in record_text
        assert "PaperClassification.lean" in record_text
        assert (appendix / "integration/PaperClassification.lean").is_file()
        assert f"{len(ledger):,} declarations" in (root / "lean/README.md").read_text()
        counts = read(appendix / "evidence/growth.tsv")[-1]
        guide = (appendix / "README.md").read_text()
        for part, index in [("core", "paper-map.tsv"), ("integration", "integration/paper-map.tsv")]:
            rows = read(appendix / index)
            total = len(rows)
            theorems = sum(r["kind"] == "theorem" for r in rows)
            assert total == int(counts[part + "_declarations"])
            assert theorems == int(counts[part + "_theorems"])
            assert re.search(rf"\]\({re.escape(index)}\) covers (?:a separate )?"
                             rf"{total:,} declarations including {theorems:,} theorems", guide)
        assert "Positive scale bundle" in pdf[names["road:J"]["page"]].get_text()
        print(f"{len(pdf)} pages, {len(guides)} guides, {len(anchors)} labels, "
              f"{links} internal links, {len(records)} main declarations, "
              f"{len(read(appendix / 'paper-map.tsv'))} Appendix J declarations and "
              f"{len(read(appendix / 'integration/paper-map.tsv'))} integration declarations verified.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--paper-only", action="store_true",
                        help="Check the manuscript without loading a Lean concordance.")
    check(paper_only=parser.parse_args().paper_only)
