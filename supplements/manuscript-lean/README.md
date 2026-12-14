# Ericksen’s problem in the manuscript and in Lean

Start with [Where the proofs meet](Guide.pdf). This six-page guide shows how to read the two volumes and where the largest changes of argument occur. Both studies are independent of the [Kafadar finite-jet audit](../kafadar-finite-jets/) and the verification programs.

| Volume | Scope | PDF | LaTeX |
|---|---|---|---|
| Reader’s guide · Where the proofs meet | Reading paths, examples, five comparison labels, and the hypotheses of the joint results | [Guide.pdf](Guide.pdf) | [Guide.tex](Guide.tex) |
| I · The marked deformation | The constitutive tests, the classical reductions, the geometry of A–I, and the combined theorem | [Classification.pdf](Classification.pdf) | [Classification.tex](Classification.tex) |
| II · A cylinder on every oversized component | The compatibility cone, projective motion, transport, and the local dimension tests in J | [Appendix_J_Comparison.pdf](Appendix_J_Comparison.pdf) | [Appendix_J_Comparison.tex](Appendix_J_Comparison.tex) |

The Appendix J volume in this directory is a mathematical comparison. The [formalization progress guide](../../lean-appendix-j/Progress.pdf) separately documents the development of the proof. Folios in the running headers refer to the [manuscript](../../paper/Universal_Deformations.pdf). The contents pages link to the 36 essays in Volume I and 28 in Volume II, both by title and by type of comparison.

## How to use a page

Read the shaded assessment and **Formal scope** together. Each describes the step at issue on that page. The labels characterize the mathematics, without assigning verification scores.

| Label | What to look for |
|---|---|
| Same argument | The decisive inference agrees, even when one proof supplies more detail. |
| Translation | An explicit change of representation explains the apparent difference. |
| Different proof | A substantive step or construction changes. Locate the shared conclusion used next. |
| Scope | Compare hypotheses, direction of implication, and strength of the result. |
| Companion interpretation | The essay supplies a mathematical reconstruction beyond the formal argument. |

The header gives printed manuscript pages. The line below the title gives one entry point in each selected module. For instance, Main AffineShiftRigidity:99 opens [the statement of the shift lemma](../../lean/Ericksen/AffineShiftRigidity.lean#L99). Main, J, and Joint refer to [the classification project](../../lean/Ericksen/), [standalone Appendix J](../../lean-appendix-j/AppendixJ/), and [the integration sources](../../lean-appendix-j/integration/). The names omit the file extension `.lean`. The three declarations at the foot of the essay are starting points. Use the complete selection in [sources.md](sources.md) to follow the proof.

For the shortest route, compare A20 (pp. 104–106 in the manuscript) and A24 (p. 117), then J17 (pp. 186–187). The first changes the proof of finiteness. The second changes the construction of a field uniquely fixed by the frame equations and the prescribed data. The third recovers the same degree in a different order of proof.

## Suggested readings

| Question | Read | Mathematical comparison |
|---|---|---|
| Can the repeated eigenvalue split at the particle? | A04, A13 | A pointwise determinant identity and a homogeneous equation for squared divergence resolve two different regularity issues. |
| Must one construct the flow coordinates? | A07–A11, A14–A16 | Inverting leaf primitives, computing both second forms, and projecting a section to its horizontal metric. |
| How can a statement about functions become a finite algebra problem? | A17, A20, J03 | The same graded argument applies to the defect fiber, a rank-one matrix cone, and the bracket projection. |
| Which state is measured? | A17–A18, A22–A24, J01–J03, J21 | Distinguish a patch closure, the full complex compatibility ideal, and changes of coordinates on a component. |
| What does a limiting cylinder imply? | A25–A30, A33–A34, J19–J20 | A realized limit requires a return argument. A complex incidence requires a local dimension argument. |
| Can one recover the Chern calculation? | J04–J13 | The trace detects a signed projection degree. The second moment of the shifts recovers the intersection expression. The sampled spaces have their own proof. |
| Where does the pressure obstruction enter? | J14–J18 | Compare the residue functional, the degree ratio, and descent through the two coefficient directions. |
| Which computational steps differ? | J19, J21–J28 | Separate the determinant from the tangent identification, the different section counts, and the replacement quartics. |
| Which implications remain conditional? | A01, A06, A35–A36, J28 | The ordered dimension input is discharged in the joint project. General finite-regularity necessity retains the interior regularity hypothesis. |

## What the evidence supports

The mathematical explanations are readings of proofs. An equality, change of basis, or local coordinate calculation in these studies may be supplied to connect two arguments. It is not automatically a separate Lean theorem. In particular J05 and J12 give conventional geometric reconstructions. The finite trace and dimension inequalities must stand on their own. We have not inferred motives from the choice of argument, made claims about absent library support, or treated an earlier conditional step as an open final obligation.

The three release indexes are the [main paper map](../../paper-lean-map.tsv), [standalone J map](../../lean-appendix-j/paper-map.tsv), and [integration map](../../lean-appendix-j/integration/paper-map.tsv). Further records include the [main results ledger](../../lean/results.tsv), [main audit](../../lean/Audit.lean), [joint theorem statements](../../lean-appendix-j/integration/PaperClassification.lean), [joint audit](../../lean-appendix-j/integration/Audit.lean), and [recorded checks](../../lean-appendix-j/evidence/checks.txt).

The joint audit covers 32,083 declarations, including 13,686 theorems. The two volumes select examples to explain differences in reasoning. The [dependency checks](../../lean-appendix-j/evidence/checks.txt) distinguish conclusions that use the dimension proof from those requiring interior regularity. A hypothesis can enter as an ordinary argument without appearing in an axiom audit.

For the manuscript and the exact Lean sources used here, consult the [repository manifest](../../SHA256SUMS). Both projects use Lean 4.19.0. Their Lake manifests pin mathlib and the other dependencies.

## Following a source citation

[Source readings](sources.md) expands each essay key to linked declarations and local statement fragments. [The tab-separated map](correspondence.tsv) contains 349 readings of 330 distinct declarations in 241 files. Repeated uses are intentional. For instance the local return theorem can also delimit the scope of a later limit argument. The map is selective. It does not claim exhaustive coverage of the development.

- `study` is the printed essay key. `printed_focus` is its principal manuscript location. `relationship` and `mathematical_comparison_tex` describe the comparison at essay level.
- `assessment`, `comparison`, and `formal_scope` reproduce the short assessment and its qualification for each essay.
- `declaration`, `source`, and `line` locate the formal text. Paths start at the repository root. The table on each PDF page prints up to three local names. The map includes all readings.
- `ledger_reference` and `ledger_anchors` retain the release mapping, which may cover a different passage from the essay focus. `index_origin` identifies the relevant index. Basic interface definitions absent from the indexes are explicitly taken from source.
- `local_source_fragment` is a whitespace-normalized locator. Read the surrounding namespace, variables, typeclasses, included arguments, and definitions in the linked file before using a statement. `module_imports` lists direct file imports. Only proof terms or explicit dependency checks can establish use of a particular theorem.
- `project` distinguishes main, standalone J, and integration sources. `source_kind` distinguishes theorems under their stated hypotheses from definitions. `source_sha256` pins the complete source file.

## Installation and reproduction

This directory is `supplements/manuscript-lean/` in the repository. All three PDFs can be read independently of the repository. The root `SHA256SUMS` covers the entire release. The local `SHA256SUMS` covers the companion alone.

From this directory in the extracted repository, use Python 3.10 or later to check the locators. No third-party Python packages are required.

```sh
sha256sum --check SHA256SUMS
python3 evidence.py --check
```

The [locator script](evidence.py) resolves names against the indexes and source, checks the generated tables and maps, and reports ambiguity. Running it without `--check` regenerates those files after source edits. This is a location and consistency check. It neither invokes Lean nor checks the mathematical interpretations.

The checked-in `.list` and `.trails` files allow the comparison volumes to be built from this directory alone. Use pdfLaTeX with Latin Modern, microtype, AMS packages, mathtools, booktabs, tabularx, TikZ, fancyhdr, and hyperref. From this directory run

```sh
mkdir -p build
for name in Guide Classification Appendix_J_Comparison
do
  pdflatex -halt-on-error -output-directory=build "$name.tex"
  pdflatex -halt-on-error -output-directory=build "$name.tex"
done
```

The regenerated PDFs will appear under `build/`. Byte hashes can vary with the TeX distribution and build time. Keep [format.tex](format.tex) with all three sources.
