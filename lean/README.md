# The classification in Lean

This project starts with a placement and a marked particle. It asks whether the placement near that very particle belongs to one of the families in Table 11. Identifying the deformation on a convenient regular patch is an intermediate step. A local formula must still describe the placement at the mark, even when the coordinates used to obtain that formula become singular.

The [first companion volume](../supplements/manuscript-lean/Classification.pdf) follows the mathematics from the pressure tests to the converse. The [declaration map](../paper-lean-map.tsv) locates results in the manuscript. The [results ledger](results.tsv) records the hypotheses and conclusions for 9,430 declarations.

## How the projects fit together

The [classification theorem in this project](Ericksen/FiniteClassificationAssembly.lean), `Ericksen.Variable.finite_incompressible_classification`, exposes two inputs for necessity.

| Input | What supplies it |
|---|---|
| `orderedSpectralDimensionBound` | The [dimension proof](../lean-appendix-j/integration/PaperDimension.lean) covers every positive simple spectrum. The [joint theorem](../lean-appendix-j/integration/PaperClassification.lean) supplies the ordered form used here. |
| `analyticConstraintInterior` | Morrey’s interior regularity theorem, invoked in Lemma B.18. This remains an external hypothesis for general incompressible necessity when the strain invariants vary. |

The joint proof covers the smooth fixed-invariant case without the second input. The [converse](Ericksen/FiniteListedSufficiency.lean) and the [compressible classification](Ericksen/Compressible.lean) need neither input.

For examples, compare the [nine-energy criterion](Ericksen/FiniteNineCoefficientCriterion.lean) with the [six pressure tests](Ericksen/FiniteSixPressures.lean), or follow the construction of a [common infinitesimal similarity](Ericksen/CommonSimilarity.lean) from a prescribed relation among the variations of a frame.

## Build and audit

From this directory, with elan, Git, and Python 3 installed, run

~~~sh
lake exe cache get
bash scripts/check.sh
~~~

The [check script](scripts/check.sh) checks the import graph, builds the 2,571 production modules and umbrella, checks the classification statements, and runs the [axiom audit](Audit.lean) and negative controls. The [build record](evidence/VERIFICATION.md) covers this project in isolation.

To check the final classification with the dimension theorem supplied, obtain the dependency cache in the [second project](../lean-appendix-j/README.md) and run `make lean-joint` from the repository root. Read the [joint dependency checks](../lean-appendix-j/evidence/checks.txt) alongside the theorem statements.
