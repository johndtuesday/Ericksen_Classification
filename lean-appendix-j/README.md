# Appendix J in Lean

What prevents a four-dimensional component of the compatibility cone from passing through a cylindrical state? The proof first shows that such a component would have to meet a cylinder. The local equations at the cylinder then rule out the component. This project supplies the dimension bound needed to obtain a symmetry of a real deformation in Appendix G.

The [manuscript](../paper/Universal_Deformations.pdf#page=187) develops the argument on printed pp. 175–202. [Volume II of the comparison](../supplements/manuscript-lean/Appendix_J_Comparison.pdf) explains where the algebra in Lean agrees with the geometry in the paper and where the proof changes.

## Statements and dependencies

| Question | Where to look |
|---|---|
| Which ring and which spectra? | [PaperDimension](integration/PaperDimension.lean) proves J.S1 for the paper’s seventeen coordinates, for any ordering of the positive, pairwise distinct squared stretches. No product normalization is needed for this bound. |
| How is the bound applied? | [PaperClassification](integration/PaperClassification.lean) supplies the ordered bound to the [main classification](../lean/Ericksen/FiniteClassificationAssembly.lean). Only Morrey’s interior regularity principle remains external for general incompressible necessity. |
| How can I check the result? | [Audit](integration/Audit.lean) checks the statements and dependencies. The [recorded results](evidence/checks.txt) cover both projects, the integration, and the joint audit. |

The [standalone map](paper-map.tsv) covers 22,341 declarations including 5,232 theorems. The [integration map](integration/paper-map.tsv) covers a separate 312 declarations including 261 theorems. The [progress guide](Progress.pdf) and [development record](STAGE.md) preserve intermediate results and the assumptions made at each point. For the final theorem, see [the last page of the guide](Progress.pdf#page=141).

## Building the proof

Use Lean 4.19.0 and the checked-in Lake manifest. For the Python comparisons in a full checkout, install the [repository requirements](../requirements.txt). From this directory run

~~~sh
lake exe cache get
bash check.sh
~~~

The [check script](check.sh) builds the standalone project, audits the mapped declarations, and checks examples and statements. The [main project](../lean/README.md) can be built separately. To check both results together, obtain the dependency caches in both projects and run `make lean-joint` from the repository root.

The Heisenberg determinants and the polynomial comparisons can use substantial memory. Try `LEAN_NUM_THREADS=1 bash check.sh` to reduce concurrency. The following optional loop builds the 28 column modules in sequence from this directory.

~~~sh
for kind in Ordinary Special; do
  for n in {0..13}; do
    LEAN_NUM_THREADS=1 lake build "AppendixJ.Radix${kind}${n}" || exit 1
  done
done
~~~

## Check the connection to the classification

For the focused dimension check, run the following from `lean-appendix-j/` in a complete checkout with the dependencies installed in both projects.

~~~sh
(cd ../lean && lake build Ericksen.FrameRank Ericksen.GradedCompatibilitySeeds Ericksen.WeightedPolynomialEvaluation)
bash integration/check.sh --rows
~~~

This builds the required 38 main modules and checks 55 declarations, including 45 theorems, across five integration modules. It checks PaperSeeds and PaperRows against the original coframe and ideal. The last theorem takes the exact conclusion of [exists_bracket_pivot](integration/ClassificationTarget.lean) as a parameter. Its proof uses [compatible_zero_brackets](../lean/Ericksen/ZeroTwistFibre.lean). That longer dependency chain is outside this check. The remaining center and cylinder tests are listed in [STAGE.md](STAGE.md).

In a complete checkout with the original Lean project already compiled, run

~~~sh
bash integration/check.sh
~~~

This checks all 312 [integration declarations](integration/paper-map.tsv). With the original umbrella and ledger present it also checks all three maps in one environment. The proof of `finite_classification` must use the actual section theorem, the original coframe, and the previously compiled finite classification. The fixed-invariant and analytic chart results must avoid the analytic interior input. With a separate main build set `ERICKSEN_BASE_OLEANS` to its absolute `lib/lean` directory. Both projects use the same pinned dependencies.

For the audit through the original dimension statement with G.S1 applied directly, run the following from this directory with the main dependencies installed.

~~~sh
(cd ../lean && lake build Ericksen.FramePatch Ericksen.FiniteBracketProjection Ericksen.AffineDimensionComparison Ericksen.QuotientFrameDerivations Ericksen.FrameRank Ericksen.GradedCompatibilitySeeds Ericksen.WeightedPolynomialEvaluation)
bash integration/check.sh --coframe
~~~

This mode uses 541 main modules and checks 298 mapped declarations, including 247 theorems. It omits [ClassificationAssembly](integration/ClassificationAssembly.lean) and [PaperClassification](integration/PaperClassification.lean), which require the classification project beyond the ring construction. It includes [PaperDimension](integration/PaperDimension.lean) and the [nonreal final-coordinate test](tests/ComplexSlot.lean).

The optional checks below are useful for following individual calculations. They are separate from the joint classification. To rebuild the progress guide, run `pdflatex Progress.tex` twice in this directory.

## Replay the proof terms and compare coefficients

For a separate replay of the standalone proof terms, run `lake env python3 tests/replay_project.py` after building it. The [driver](tests/replay_project.py) follows the import graph. It checks that every mathematics module occurs and that all mapped sources belong to the graph. The [Lean check](tests/ReplayProject.lean) imports the preceding dependencies afresh for each group and reconstructs its proof terms. The kernel must accept every mapped declaration in the named module. To resume, pass `--first N` with the first module number in an unfinished group. The default checks a single module at a time. On limited memory, use the commands below for the final arithmetic modules. For earlier modules one can increase the group size with `--batch`. The [label tests](tests/AllLabels.lean) fix the order-free statement of the bound.

In the recorded import order the two large quadratic proofs are numbers 1631 and 1632. The following commands replay through 1630, check those two from source with their kernel reductions, and resume the replay at 1633. The numbers can change if the graph changes.

~~~sh
lake env python3 tests/replay_project.py --last 1410 --batch 45
lake env python3 tests/replay_project.py --first 1411 --last 1630
lake env lean -s 131072 AppendixJ/ClaspProofQ592.lean
lake env lean -s 131072 AppendixJ/ClaspProofQ677.lean
lake env python3 tests/replay_project.py --first 1633
~~~

After a standalone build, run `lake env lean -s 131072 --run tests/ReplayClasp.lean` to replay the final collision terms. Add `-- --after-arithmetic` to import the large comparisons and reconstruct the subsequent deductions. Run `lake env lean -s 131072 --run tests/ReplayArcs.lean` for the preceding arc comparisons. The proofs of the five quadratics and the 31 batches of shared coefficients are memory intensive. On a limited machine build them one at a time. The [audit](evidence/checks.txt) distinguishes compilation from the separate replay.

The numbers in [ClaspScalars.lean](AppendixJ/ClaspScalars.lean) and the intermediate coefficient tables in `ClaspProofNodes` are proposed values. Each use requires a proof of agreement by [Step.supply](AppendixJ/ClaspSteps.lean). The [comparison](AppendixJ/ClaspCompare.lean) retains the expression and its meaning after every substitution. An independent check of the 21 final source rows is available from the full checkout with `python3 tests/check_axial.py`.

Run `lake env lean -s 131072 --run tests/ReplayAxial.lean` after building the standalone project to reconstruct the 136 mapped declarations in 27 modules. See the [statement checks](tests/Axial.lean). In the complete checkout, with the verification requirements installed, run `python3 tests/check_axial.py` from this directory to recover the row data and the two combinations from the coframe calculation.

Run `lake env lean -s 131072 --run tests/ReplayUnmixed.lean` after building the standalone project to replay the 437 mapped declarations in the 153 modules. The [statement checks](tests/Unmixed.lean) include the comparison, the six orders, and the local geometric consequences.

Run `lake env lean -s 131072 --run tests/ReplayEnds.lean` after building the standalone project. The kernel reconstructs the 439 mapped declarations in the 100 endpoint modules from their proof terms. The [endpoint tests](tests/Ends.lean) check the hypotheses of the resulting statements. To compare the tables with the original coframe calculation, run `python3 tests/check_endpoints.py` with the full repository and the verification requirements installed. The script reads the existing E4 files, checks 369 coefficients and 413 multipliers, and applies the nine moving corrections to the original jets. It makes no changes to the certificates. The Lean proofs have no dependency on this script.

After building the standalone project, run `lake env lean -s 131072 --run tests/ReplayExact.lean` to replay the 593 mapped declarations from the 158 modules in dependency order. The kernel checks the proof terms independently of the tactic that supplied the polynomial expressions. The [examples](tests/Exact.lean) cover the comparisons, the two choices of cuts, the count, and the remaining hypothesis. The coframe mode of `integration/check.sh` also replays the 11 declarations from [PaperExact](integration/PaperExact.lean).

Run `lake env lean --run tests/ReplayMinus.lean` after the build to replay the 362 declarations in the 69 negative-sign modules. The replay checks each module in dependency order, retaining the checked kernel environment across module boundaries. The coframe mode also replays [PaperMinus](integration/PaperMinus.lean). The [examples](tests/Minus.lean) check both sections and the consequences for an ordered spectrum.

Run `python3 tests/check_minus.py` with the repository requirements to compare the Lean tables against the exact coframe calculation. This reads the existing `genminus` and `progminuscert` files from the endpoint job. It checks the six solutions, all 818 terms across the 22 rows, and the multipliers for all fourteen powers. Lean separately checks every cleared identity with kernel reduction. The Python test supplies a transcription check and does not enter the proof.

Run `lake env lean --run tests/ReplayPlus.lean` after the build to replay the 210 declarations in the 33 positive-sign modules. The coframe mode also replays [PaperPlus](integration/PaperPlus.lean).

The [determinant replay](tests/ReplayRadix.lean) starts from earlier prerequisites. It checks the 88 determinant modules in the kernel without rerunning the proof tactics. Run the first two commands below for the two groups in order, or omit the arguments and run the program once for both. The coframe check separately replays PaperRadix against the checked modules. Reducing the integer identities in the kernel can take several minutes.

The [moving-section replay](tests/ReplaySweep.lean) imports the earlier prerequisites and rechecks the proof terms from 39 mathematics modules in a fresh environment. The [cubic](tests/ReplayThird.lean), [transverse](tests/ReplayTransverse.lean), and [coefficient](tests/ReplayBalance.lean) replays remain available separately. Run the replays after the standard check.

~~~sh
lake env lean --run tests/ReplayRadix.lean -- --minors
lake env lean --run tests/ReplayRadix.lean -- --points
lake env lean --run tests/ReplaySweep.lean
lake env lean --run tests/ReplayThird.lean
~~~

With the [Python dependencies](../requirements.txt) installed, run this optional calculation from the Appendix J directory in the publication checkout.

~~~sh
python3 tests/check_transverse.py
~~~

The [two-coordinate check](tests/check_transverse.py) starts with the table comparison. It then verifies the two pivot right sides, compares the second displacement with the full graph, and computes the mixed quadratic terms directly. It tests both remainder coefficients over $\mathbb Q(s,u,a)$. Lean obtains the cubic comparison independently from the [six binary identities](AppendixJ/ThirdProfiles.lean).

The [table comparison](tests/check_balance.py) checks the 168 quadratic and 24 binary coefficients individually. This runs [the earlier comparison](tests/check_pivot_rows.py) first. The [directional calculation](tests/check_polar.py) recomputes the 28 quadratic and four cubic readings per equation, solves for the six coefficients with unit normalization, and verifies their denominators. It agrees with the full polynomial calculation. It also reads the six literal polynomials in [PolarVector](AppendixJ/PolarVector.lean) and checks all 30 equalities in [Polar.Pairings](AppendixJ/PolarWitness.lean) by exact arithmetic outside Lean. Lean proves that those equalities suffice on the stated chart. Lean proves the 28 quadratic equalities from the coframe. The weighted combination of the six binary identities gives the cubic comparison on the chart.

The earlier comparison reconstructs 22 ambient polynomials with the registered cylinder-angle-relative routines. Row numbers start at zero. It checks the seven linear forms, the second-order pivot correction, the nine projected quadratics, the [explicit linear corrections for the six cubic rows](STAGE.md#linear-corrections-to-use-for-the-cubic), and a relation among six quadratics in all seven free variables. It then restricts the corrected cubic, reduces it modulo the conic, compares B, C, and k to the archived forms, and checks the final denominators. This is exact rational function arithmetic. The calculation uses the cut $z_4=0$ and does not check the eight-variable completeness assertion in J.5.2. It supplies no premise to Lean and writes no certificate.

## Check the angle formulas and the exceptional poles

In the publication checkout the ordinary check also compares the six literal right sides in [AngleForms](AppendixJ/AngleForms.lean) with the archived numerator and denominator strings for B, C, and k. Lean proves the corresponding six polynomial identities. The [text comparison](tests/check_angle_forms.py) only identifies the literals with the archive.

For the separate characteristic-zero check install the [Python requirements](../requirements.txt) and run the following from this directory.

~~~sh
python3 tests/check_collision_layers.py
~~~

This optional calculation takes several minutes. It uses the [collision circuit](../verification/checks/cylinder-collision-E3/circuit.json), takes ambient derivatives before the cuts, and evaluates all roots of each pole polynomial in a single calculation. The cut is z₄ = 0. The two runs give ranks 204, 461, and 924 in degrees four through six. The [record](evidence/checks-stage-24.txt) gives the output. The original good-reduction calculation in Table 26 uses a different linear cut. Both checks are external to Lean. The optional calculation leaves the registered jobs and receipts unchanged.

## Independent checks of the two determinant identities

In a full checkout with the [Python requirements](../requirements.txt) installed, run `python3 tests/check_jet_replay.py` from this directory. The [script](tests/check_jet_replay.py) reconstructs the eight coefficient blocks, compares all 952 Jacobian entries after the column change, and checks both determinant identities with their scalar factors. It also compares the ordered seed equations with the four cylinder calculations. It reads displayed coefficients and uses exact arithmetic. It does not import a result into Lean. The [registered tangent calculation](../verification/checks/symmetry-boundary/tangent.py) is unchanged. The [Lean comparisons](AppendixJ/RadixBridge.lean) cover every entry of the two selected submatrices, including zeros. The identity for the first determinant holds over the whole real parameter plane. The first selected minor of the Jacobian vanishes in the ordered chamber precisely on the geometric progression. The second is nonzero there.

Run `python3 tests/check_minors.py` for the second [comparison](tests/check_minors.py). It reads the cleared matrix entries from Lean, checks the selected entries and signs, and verifies both polynomial identities over the integers. The progression calculation specializes before elimination. All Python results remain external.

