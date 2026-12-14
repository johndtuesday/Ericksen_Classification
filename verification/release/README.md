# Records behind the classification

Use the [manuscript](../../paper/Universal_Deformations.pdf#page=215), especially Appendix K, to identify the mathematical claim. The files below answer different questions about that claim. The [comparison guide](../../supplements/manuscript-lean/Guide.pdf) explains how to compare a formal proof with the printed argument.

## What was checked?

| Record | Scope |
|---|---|
| [Calculation registry](../registry.json) and [full replay](../runs/full/report.json) | The recorded replay covers 34 jobs, 50 successful stages, and 32 input groups. The [verification guide](../README.md) distinguishes calculations supporting the classification from supplementary examples. |
| [Finite-jet audit](../../supplements/kafadar-finite-jets/README.md) | An independent calculation addresses the pointwise deductions in Kafadar’s proof outlines. It is separate from the classification replay. |
| [Main project](../../lean/evidence/VERIFICATION.md) and [kernel transcript](lean-kernel.txt) | The main project proves classification under two inputs. Its [compilation record](../../lean/evidence/module-build.tsv) lists the source and compiled-object hashes for 2,571 modules and their umbrella. |
| [Joint proof](../../lean-appendix-j/integration/PaperClassification.lean) and [audit](../../lean-appendix-j/evidence/checks.txt) | The dimension theorem supplies one input. Morrey’s interior regularity principle remains a hypothesis for general incompressible necessity. |
| [Independent assessment](../provenance/referee-verdict-229.md) | The assessment concerns a previous draft, including the argument at the paired poles. It predates the present dimension argument and the joint Lean proof. Its comments on proof coverage and incomplete runs describe the material examined then. |

The [mathematical obligations](../contracts/analytic-obligations.md) explain which inferences require more than an algebraic calculation. For instance, a symbolic curvature identity by itself cannot continue a physical chart. To see how the steps fit together, use the [notation guide](../notation-map.md), the [frame comparison](Notation_and_Proof_Scope.pdf), and the [source readings](../../supplements/manuscript-lean/sources.md).

## Checking the joint proof on GitHub

The [joint workflow](../../.github/workflows/lean-joint.yml) runs when a full GitHub release is published. To check a candidate before publication, go to **Actions → Joint Lean classification → Run workflow** and select its branch. The automatic run follows publication. It does not block a release. The build jobs skip prereleases. Drafts, ordinary pushes, and pull requests do not start the workflow.

The [main Lean workflow](../../.github/workflows/lean.yml) and [Appendix J workflow](../../.github/workflows/appendix-j.yml) test their projects separately. The [manuscript workflow](../../.github/workflows/verify.yml) checks the paper and replays the computations. To see where the main classification receives its dimension theorem, use the joint run for the commit of interest.

1. Two Ubuntu jobs check the manifest and build the main library and the Appendix J library in parallel. The [setup script](../../.github/scripts/prepare-lean.sh) checks that the toolchains and package revisions agree. It verifies the installer by SHA-256 and obtains the mathlib cache.
2. A third job restores both sets of build outputs from the same run. It shares one copy of the pinned dependencies between the two projects to conserve disk space. It then calls `make lean-joint` at the repository root. Lake can rebuild any stale targets.
3. The [integration script](../../lean-appendix-j/integration/check.sh) compiles the joint modules. The [audit](../../lean-appendix-j/integration/Audit.lean) checks the theorem statements, dependencies, and axioms. The workflow requires both the integration count and the count across all three declaration maps. It also checks that `finite_classification` uses the dimension proof and the explicit interior regularity input.

For this checkout the two counts are **312** and **32,083**. The latter includes the former. The [recorded verification](../../lean-appendix-j/evidence/checks.txt) documents the original compiler runs. For evidence from GitHub, check the run’s commit, final job status, and `lean-joint-log` artifact. A partial log can survive a failed run.

### Resources and troubleshooting

Each job runs on Ubuntu 24.04 with a 355-minute timeout. The workflow sets `LEAN_NUM_THREADS=2` to limit memory use. The workflow requests one day of retention for the two temporary build archives and 14 days for the joint transcript, subject to repository settings. The archives contain generated project files. They are unnecessary for a source release.

The polynomial proofs can require substantial memory. If a job runs out of memory, try `LEAN_NUM_THREADS=1` on a machine with more memory. If a job times out or an intermediate archive has expired, inspect the failing step and rerun all jobs on a suitable runner or follow the [local commands](../../README.md#reproducing-the-work) on the same commit. When running locally, check that the combined count appears in the output. The two standalone tests alone do not exercise the integration.

## Provenance and reproduction

The [input manifest](../inputs.json) specifies the exact bytes used for each computation. The [file ledger](../provenance/members.tsv), [source edits](../provenance/source-edits.json), and [job crosswalk](../provenance/replay-crosswalk.tsv) trace the calculations to their original sources. The [retired jobs](retired-jobs.tsv) do not enter the replay. Historical transcripts retain their original file names, page references, and proof status.

The [paper build log](paper-build.log) records the typesetting passes. Use the [publication checks](publication-checks.txt) for the current page count, links, and proof maps. Page counts in Lean build transcripts refer to the manuscript at the time of each build. The [anchor table](../../paper/anchors.tsv) uses printed folios, including the Roman numbering of the preface where applicable. The [roadmap index](../../paper/roadmaps/pages.tsv) and the three declaration maps refer to the same manuscript. The [root instructions](../../README.md#reproducing-the-work) cover the build and checks.

For work on the manuscript, set `ERICKSEN_QA_DIR` before compiling to retain the auxiliary files. Run the following from the repository root after changing a numbered location.

~~~sh
export ERICKSEN_QA_DIR="$PWD/build/qa"
make paper
python paper/update_page_maps.py "$ERICKSEN_QA_DIR/Universal_Deformations.aux"
python supplements/manuscript-lean/evidence.py
make check
~~~

The last two commands regenerate the companion locators and check the paper and recorded evidence. Inspect the companion page references after any change to the printed folios. Follow the [companion build instructions](../../supplements/manuscript-lean/README.md) for changes to its text or generated tables.

Figure 1 comes from [TikZ](../../paper/figures/case-tree.tex). To rebuild the Part IV drawings run `python paper/figures/part-iv/build.py` before compiling. The illustration in the repository introduction is a PNG rendering of [Figure 15](../../paper/figures/case_atlas.pdf). It can be regenerated with Poppler.

~~~sh
pdftoppm -scale-to 1700 -singlefile -png paper/figures/case_atlas.pdf paper/figures/case_atlas
~~~
