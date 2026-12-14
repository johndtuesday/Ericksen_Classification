# Appendix J verification, stage 44

The [guide](Progress.pdf) follows the printed subsections. Pages 19–34 cover residues, projection, and trace. Pages 35–42 follow the moving family, changes of labels, and cylinder incidence. Pages 43–46 connect the coframe to the original classification ring. [Pages 47–50](Progress.pdf#page=47) explain the two finite systems and the remaining tests. [Pages 51–54](Progress.pdf#page=51) explain the polynomial formulation. [Pages 55–58](Progress.pdf#page=55) follow one fixed section through its linear, quadratic, and cubic equations. [Pages 59–62](Progress.pdf#page=59) explain the variations of the actual coframe and the implicit graph. [Pages 63–66](Progress.pdf#page=63) trace six quadratic forms to the coframe. [Pages 67–70](Progress.pdf#page=67) complete the nine comparisons and isolate the cubic input. [Pages 71–75](Progress.pdf#page=71) reduce the cubic comparison to a question in six dimensions. [Pages 76–83](Progress.pdf#page=76) inventory the polynomial work, follow the fixed-angle calculation, and explain the two minors. [Pages 84–88](Progress.pdf#page=84) derive the six quadratic profiles, the second displacement, and the two-coefficient test. [Pages 89–96](Progress.pdf#page=89) follow the cubic calculation, the two planar orders, and the local dimension proof. [Pages 97–104](Progress.pdf#page=97) explain the ordinary moving section, the progression determinant, and the tests needed at a fixed spectrum. [Pages 105–111](Progress.pdf#page=105) prove the Heisenberg minors and explain the eighteen-point criterion and endpoint elimination. [Pages 112–116](Progress.pdf#page=112) give the positive-sign proof, the collision plane, and the reduced criterion. The [standalone map](paper-map.tsv) lists 22,341 declarations and the [integration map](integration/paper-map.tsv) lists 312. Pages 117–121 cover the two sections at the negative rank exception. [Pages 122–125](Progress.pdf#page=122) follow the second variation from the coframe to the six- or eight-point criterion. [Pages 126–129](Progress.pdf#page=126) explain the unmixed endpoint and the power identities. [Pages 130–131](Progress.pdf#page=130) complete the comparisons and return to the six endpoints. [Pages 132–134](Progress.pdf#page=132) give the two quartics at a positive collision and explain the comparisons. [Pages 135–136](Progress.pdf#page=135) follow the mixed quartic to the coframe and list the remaining rows. [Pages 137–138](Progress.pdf#page=137) explain the two lifts and the reconstruction of a cubic.

[Pages 139–140](Progress.pdf#page=139) close the positive collision and give the invariant-ideal theorem. [Page 141](Progress.pdf#page=141) follows the proof to the original marked placement.

## Stage 44 · The dimension theorem and the classification

**Theorem J.S1, pp. 175 and 202, and Theorem 16.1, p. 50.** The [paper theorem](integration/PaperDimension.lean) uses the original `Ericksen.Frame.paperIdeal`. Positivity and pairwise distinctness suffice. The product need not be one and the labels need not be ordered. The Krull bound passes to the radical, to every component, and to every closed point, including the vertex.

**Why the two orders agree.** At a constant state, [exchanging the first two labels](AppendixJ/CenterLabels.lean) carries $[1:v:w]$ to $[1:1/v:w/v]$. If $v=0$, joint nullity forces the first and third squared stretches to coincide. This exchange and reversal cover all six orders. The generating algebra is unchanged. The [component proof](AppendixJ/AnyLabels.lean) only reorders that frame. It does not assume equivariance of the coordinate ideal. In the physical proof the squared stretches have already been ordered, so [the section argument](integration/PaperExact.lean) applies with `Contact.sections` directly.

**Theorem 10.1, p. 34.** The [joint results](integration/PaperClassification.lean) are in `Ericksen.AppendixJ.Integration`.

| Result | Scope | Analytic input |
|---|---|---|
| `ordered_spectral_dimension` | Exactly `Variable.orderedSpectralDimensionBound` | None |
| `fixed_classification` | Smooth chart, locally constant invariants | None |
| `analytic_classification` | Smooth chart, placement analytic at the mark | Analyticity at the mark is given |
| `analytic_germ_classification` and `analytic_germ_six` | Original physical germ, universal equilibrium or six tests | Analyticity at the mark is given |
| `chart_classification` | General smooth chart | Morrey for necessity |
| `finite_classification` | Marked $C^3$ germ, original placement and topological inverse | Morrey for necessity |
| `nine_classification` and `six_classification` | Local unit volume and individual pressure germs for the fixed energies on pp. 31 and 33 | Morrey for the implication to a listed germ |

The analytic input is the explicit proposition [analyticConstraintInterior](../lean/Ericksen/ProperEllipticInterior.lean). It is a theorem hypothesis. The [dependency test](integration/Audit.lean) distinguishes it from the three standard Lean axioms and checks that the final proof actually uses the collision argument. [Sufficiency](../lean/Ericksen/FiniteListedSufficiency.lean) is independent of both original inputs. The proof does not require the optional 32-direction count in J.S4. Formalizing each printed intermediate argument or external script is a different question from proving the classification by this route.

Stage 44 adds eight standalone theorems, fifteen integration theorems, and 472 Lean lines. The three maps now cover 32,083 declarations, including 13,686 theorems. See [growth](evidence/growth.tsv) and the [audit](evidence/checks.txt).

The entries below describe earlier checkpoints. Their lists of pending work are historical.

## Stage 43 · Both quartics and the dimension bound

**J.6.5, p. 199.** At $s=u^2$ with $u>0$, $u\ne1$, and $ua^2=-1$, the two quartics have only the origin as a common zero on the plane left by the five squares. Lean checks both complex roots in one argument. No exceptional value of Table 26 is excluded.

| Comparison | Ambient rows numbered from zero | Conclusion |
|---|---|---|
| [Quadratic](AppendixJ/ClaspQuadratics.lean) | 56, 57, 592, 677, 681 | Agreement on the seven-dimensional tangent space |
| [Cubic](AppendixJ/ClaspCollision.lean) | 56, 57, 178, 592, 677, 681 | Agreement on the graph through the second displacement |
| [Two combinations](AppendixJ/ClaspCollision.lean) | All 21, including the five multiplied rows | `Contact.comparison` gives `Axial.Task` through `Contact.task`. The theorem `Contact.local_bound` requires no row comparison. |

**Why the two orders differ.** After correction, the constant and linear terms vanish. The quadratic can be read from the tangent alone. For the cubic, the bend of the graph also contributes through the quadratic form. Only after these coefficients agree in every direction can we read the second fourth-order equation on the two axes. The [guide](Progress.pdf#page=139) gives the Taylor formula.

**How the shared calculations are checked.** The six expressions have 900 distinct subexpressions after sharing repeated nodes and ignoring collection markers. The 31 batches check 1,555 intermediate coefficient lists at 507 of those nodes. The lists have 10,499 nonzero entries. Each [replacement](AppendixJ/ClaspSteps.lean) has to preserve the coefficient at that order for arbitrary displacement and admissible parameter. Lean [identifies each expression](AppendixJ/ClaspCompare.lean) with the original corrected row and checks the scaled result. These calculations use `decide +kernel`. Neither the Python replay nor a separate pole computation is a premise.

**J.6.5, J.7, and J.S1, pp. 175 and 199–202.** The [endpoint and positive-section theorem](AppendixJ/ClaspSections.lean) supplies `Exact.Tasks`. With the two negative sections and ordinary contact this proves `Jet.finiteTests`. The [standalone theorem](AppendixJ/ClaspFinish.lean) joins these tests to incidence and the Heisenberg minors. For the ordered ruler $(s,1,u)$ it proves the transcendence-degree bound of three on the full quotient by any ideal with `InvariantData` and the stated nonzero-point coframe. Primality and radicality of the ideal are not hypotheses.

**At the end of Stage 43.** The next step was to apply [dimension_from_sections](integration/PaperExact.lean) to `Contact.sections`, then check the ordered dimension input and its use in the classification theorem. The two projects and the original adapter remain separate here. Morrey's interior regularity principle is still an independent analytic input. The optional numerical refinement of J.S4 is outside this route.

## Stage 42 · Higher orders on one graph

**J.6.5, p. 199.** At a positive simple collision $s=u^2$, with $ua^2=-1$, the mixed quartic leaves the two axes of the collision plane. Both complex roots are included. The theorem [ArcJet.on_one_graph](AppendixJ/ArcsFinish.lean) puts the complete rows and the partial comparisons on a single reduction with the required tangent. The first quartic is unconditional under these collision hypotheses. The second still depends on the identities below.

| Original row numbers, starting at zero | Scope of the coframe comparison |
|---|---|
| 32, 53, 80, 113, 298 | Complete for every occurrence after multiplication by a free coordinate. |
| 3, 13, 24, 41, 44, 97, 130, 156, 181, 182 | Complete as direct rows, including the full cubic and both fourth-order readings. |
| 178 | Only the full cubic remains. |
| 56, 57, 592, 677, 681 | The full quadratic and cubic remain. |

**Why the comparison is still needed.** [Every corrected row](AppendixJ/ArcsOrder.lean) has order at least two and agrees with its original equation modulo the common pivot and cut ideal. Lean checks the [seven pivots](AppendixJ/ArcsLift.lean) on the general quadratic path and on the two axis paths through degree three. On the first axis the cubic displacement is essential to the calculation. These [path comparisons](AppendixJ/ArcsApprox.lean) identify the cubic on the plane and the fourth-order readings on both axes. Before the second combination gives a fourth-order equation, its lower orders must cancel in the full seven-dimensional space.

**How the checks are made.** [Short.sound](AppendixJ/ArcsShort.lean) permits a product to be omitted when a coefficient is proved to vanish. Each shared expression is identified with its original equation by structural equality. For rows 181 and 182, [four groups](AppendixJ/ArcsPartition.lean) cover the free coordinates. [Inclusion and exclusion](AppendixJ/ArcsPolarize.lean) recover a cubic from four restrictions. [The reconstruction](AppendixJ/ArcsComplete.lean) also checks homogeneity of the tabulated terms. These are polynomial identities valid for arbitrary directions.

**Remaining input.** The [index theorems](AppendixJ/ArcsResult.lean) give both lists of original row numbers. [ArcJet.OpenValues](AppendixJ/ArcsFinish.lean) asks only for the five quadratic and six cubic identities on this graph. The sufficient tests in `by_pieces` allow each cubic to be divided into four comparisons. The implication `collision_task` derives `Axial.Task` at every positive simple collision from the finite checks, without a graph or a spectrum among its inputs. Given the identities, `local_bound` proves the transcendence-degree bound at the collision. The classification-ring assembly and Morrey's regularity input are separate. The optional 32-direction refinement is independent.

**Checks.** See the [record](evidence/checks-stage-43.txt), [statement checks](tests/Arcs.lean), and [replay program](tests/ReplayArcs.lean). Use `LEAN_NUM_THREADS=1 lake build AppendixJ.ArcsFinish` to limit memory pressure, followed by `lake env lean -s 131072 tests/Arcs.lean`. The targeted replay is `lake env lean -s 131072 --run tests/ReplayArcs.lean -- --after-arithmetic`. Omit the final two arguments for the slower replay starting only with the older imports. The independent Python and E3 checks supply no Lean axioms.

## Stage 41 · The mixed quartic in the ambient reduction

**J.6.5, p. 199.** [Collision.mixed_ambient](AppendixJ/FlashComplete.lean) gives an element of the fourth-order equations for a reduction with the prescribed tangent. Its restriction is $768a^6(a^2-1)x^2t^2$ wherever $s=u^2$, $ua^2=-1$, and the spectrum is positive and simple. Every direction still under consideration must lie on one of the two axes. Both choices of the complex root are included.

The [spatial derivatives](AppendixJ/FlashEquations.lean) are taken in the ambient coordinates before imposing the cuts. The [correction argument](AppendixJ/FlashResiduals.lean) removes a linear part only by elements of the pivot and cut ideal. Lean checks the [seven pivots](AppendixJ/FlashChecks.lean) on a line and on a curved lift of the plane. For a row multiplied by a free coordinate we need its quadratic in all seven variables and its cubic only on the plane. [Reconstruction](AppendixJ/FlashReconstruct.lean) derives the quadratic of row 298 from three overlapping restrictions. [Structural comparison](AppendixJ/FlashIdentity.lean) identifies the shared expression with the actual iterated derivative.

| Original row indices | Status at stage 41 |
|---|---|
| 32, 53, 80, 113, 298 | Complete. Each occurs only after multiplication by a free coordinate. |
| 3, 156 | The first test is complete. For direct use in the second, prove the cubic on all seven coordinates and the fourth-order values on both axes. |
| 13, 24, 41, 44, 56, 57, 97, 130, 178, 181, 182, 592, 677, 681 | Prove the fourteen direct comparisons on the same graph. |

[Collision.Pending](AppendixJ/FlashAxes.lean) gives the remaining hypotheses. The theorems `multiplied_indices` and `remaining_indices` check the first and last lists. The theorem `all_multiplied` proves the full comparison for every row in the first list. [Collision.Upper](AppendixJ/FlashFinish.lean) specifies the higher readings on the two common rows. The resulting `collision_bound` is conditional. The endpoint and collision results must still be assembled in the classification ring. Morrey's regularity principle is separate. The optional 32-direction refinement is independent.

**Checks.** See the [record](evidence/checks-stage-41.txt), [statement checks](tests/Flash.lean), and [replay program](tests/ReplayFlash.lean). The external [coframe calculation](tests/check_axial.py) checks all 21 rows and their combinations. The registered E3 rerun produced identical output. These computations supply no Lean axioms. To limit peak memory, run the large comparisons serially, for example with `LEAN_NUM_THREADS=1 lake build AppendixJ.FlashAxes`. To repeat the targeted replay, append `-- --after-arithmetic` to the following command. The optional complete replay runs from the project directory with `lake env lean -s 131072 --run tests/ReplayFlash.lean` after building the modules.

## Stage 40 · One quartic for both axes

At the positive collision in J.6.5, p. 199, write $s=u^2$, where $u>0$, $u\ne 1$, and $ua^2=-1$. The five squares leave a plane with coordinates $x,t$. To exclude a nonzero direction it suffices to know a second quartic on the zero set of the first.

| Manuscript | Lean result | Source |
|---|---|---|
| J.6.5, p. 199 | The six multipliers give $768a^6(a^2-1)x^2t^2$ on the plane. Thus $xt=0$. | [Coefficient tables](AppendixJ/AxialTable.lean) and [mixed combination](AppendixJ/AxialMixed.lean) |
| J.6.5 and Table 26, p. 199 | On $xt=0$ the new combination with 43 multipliers gives $4a^{14}(a^2-1)P(-a^2)(x^4+t^4)$. Every coefficient of $P$ is positive and $-a^2=1/u>0$. Either axis now gives $x=t=0$. | [Second combination](AppendixJ/AxialAxes.lean), [positivity](AppendixJ/AxialPositive.lean), and [separation](AppendixJ/AxialSeparation.lean) |
| J.6.5, p. 199 | The corrected rows differ from the ambient rows by elements of the ideal of the seven pivots and three cuts. The vanishing of the lower orders is checked in all seven free coordinates. | [Corrections](AppendixJ/AxialCorrection.lean), [projection](AppendixJ/AxialProjection.lean), and [orders](AppendixJ/AxialOrders.lean) |
| J.6.5, p. 199 | For a corrected row vanishing through first order, the coefficient of order $d$ can be read along a path solving the pivots and cuts modulo $\lambda^d$. | [Approximation](AppendixJ/AxialApproximation.lean), [directions](AppendixJ/AxialDirection.lean), and [readings](AppendixJ/AxialPaths.lean) |
| J.6.5 and J.S1, pp. 199 and 175 | `Axial.binary_test` and `Axial.component_bound` deduce the binary test and the prime component bound from `Axial.Comparison`. The same implication covers both signs of $a$. | [Component bound](AppendixJ/AxialBound.lean) |

**Relation to the paper.** The printed argument uses three quartics and specializations. The two combinations above give an alternative proof of the implication from the row comparisons. Neither of the two possible positive poles in Table 26 requires a separate case here. The registered calculation is unchanged.

**Comparisons at stage 40.** The hypothesis `Axial.Task` asks for the comparison on one graph at each positive $u\ne 1$ and both square roots. [`Axial.compare`](AppendixJ/AxialPaths.lean) reduces it to the following 21 rows, numbered from zero. Eight have a first-order correction. The first test alone uses rows 3, 80, 156, and 298 by `Axial.four_readings`.

| Highest order | Rows |
|---|---|
| Fourth, on the two axes | 3, 13, 24, 41, 44, 56, 57, 97, 130, 156, 178, 181, 182, 592, 677, 681 |
| Third, since a free coordinate multiplies the row | 32, 53, 80, 113, 298 |

After the comparisons, the two extra points must be combined with the endpoint proof in the classification ring and the resulting proof audited. Morrey's interior regularity remains a separate analytic input. The optional refinement in J.S4 is independent of this route.

**Checks.** The [stage record](evidence/checks-stage-40.txt) covers the 27 new modules, [statement checks](tests/Axial.lean), [kernel replay](tests/ReplayAxial.lean), and a rerun of E3. The [exact external comparison](tests/check_axial.py) checks the seven pivots, the eight corrections, 151 quadratic and 482 cubic coefficients, all 21 plane restrictions, and 32 fourth-order axis values. It also recovers the 43 multipliers. The comparison was a hypothesis at this stage.

## Stage 39 · Both endpoints on each axis

At zero mixing, all forty quadratic forms on the same ten-dimensional plane have now been identified with the corresponding coframe variations. The comparison precedes the choice of two measurements. It therefore serves each of the three pairs in Table 27 and the additional pair at $h=2$.

| Manuscript | Lean result | Source |
|---|---|---|
| J.7.4, p. 202 | Direct comparison of rows 29, 43, 47, 53, 145, and 199. | [Row 29](AppendixJ/UnmixMatch29.lean) and [row 199](AppendixJ/UnmixMatch199.lean) |
| J.7.4, p. 202 | Compare the corrected variations for rows 44, 51, 56, 113, 178, 179, 190, 192, and 212. | [Row 44](AppendixJ/UnmixMatch44.lean) and [row 212](AppendixJ/UnmixMatch212.lean) |
| Table 27 and the additional section, p. 202 | `Unmixed.remaining` discharges `Ends.Remaining`. The forty identities give `Unmixed.sections`. At least one pair works at every positive simple spectrum. | [Sections and orders](AppendixJ/UnmixSections.lean) |
| J.7.4 and conclusion, pp. 202–203 | A prime component of dimension greater than three through an unmixed point contains the entire cylinder line in a suitable chart. | [Local bound](AppendixJ/UnmixSections.lean) and [change of chart](AppendixJ/UnmixFrame.lean) |

For $h=(s-1)/(u-1)$, the factors $h,s,h-1,s-1$, and $h+s-1=hu$ are all nonzero at a simple nonzero spectrum. This permits cancellation in intermediate derivatives. The conditions on the denominators of the four power tables enter separately. For example, at zero angle the combination for row 212 is $2mp F_{212}+(m+1)F_{55}$, where $m=(u-1)/(s-u)$ and $p=sm$. The term involving row 55 contributes to the quadratic variation even though it is a pivot of the linear equations.

**Scope.** For $1<s$ and $0<u<1$, `Unmixed.orders` supplies the six orders required by [`section_bound_off_progression`](integration/PaperExact.lean) when $su\ne1$. This stage checks the standalone proof. The existing adapter was left unchanged. On $su=1$ the same proof covers the six endpoints. The other two points on the middle axis were left for the positive collision argument. Morrey's interior regularity remains a separate analytic input.

**Checks.** The [targeted record](evidence/checks-stage-39.txt) covers 153 new modules, [statement checks](tests/Unmixed.lean), [kernel replay](tests/ReplayUnmixed.lean), and the independent rerun of the E4 calculation.

## Stage 38 · The unmixed endpoint

A single ten-dimensional plane serves the three choices of measurements in Table 27 and the extra section at $h=2$. At the endpoint, the equations numbered 0, 18, 40, 52, and 55 determine $z_7,z_{10},z_5,z_{12},z_8$, respectively. In particular, $z_8=h z_{13}/2$. The mixing angle remains free in the cancellation of the linear terms.

| Manuscript | Lean result | Source |
|---|---|---|
| J.S5, p. 200, and J.7.4, p. 202 | Derive the tangent plane from the five pivots and impose the two measurements. | [Row 55](AppendixJ/EndptPivot.lean), [graph](AppendixJ/EndptGraph.lean), and [moving ideal](AppendixJ/EndptMoving.lean) |
| J.7.4, p. 202 | Cancel the constant and linear variations at every angle for all forty rows. The coefficients lift to the original moving ideal. | [Nine combinations](AppendixJ/EndptAdjust.lean), [cancellation](AppendixJ/EndptFlat.lean), and [lift](AppendixJ/EndptLift.lean) |
| Table 27 and the extra section, p. 202 | Prove 28 squares and four cubes for the restricted numerators with their denominator hypotheses. | [Table](AppendixJ/EndptTable.lean), [successive membership](AppendixJ/EndptPower.lean), [powers](AppendixJ/EndptPowers.lean), and [denominators](AppendixJ/EndptGates.lean) |
| J.S5 and J.7.4 | Recover the relative sections from scalar identities on the plane before the cuts. | [Transfer](AppendixJ/EndptComparison.lean) and [remaining inputs](AppendixJ/EndptSections.lean) |

**How to read the comparison count.** The original row numbers run from 0 through 213. For each selected row, [Ends.Entry](AppendixJ/EndptEntry.lean) compares its corrected quadratic variation at zero on the whole plane with the recorded numerator after clearing the row denominator. The leading coefficient of the corrected equation must be nonzero. Only that coefficient is cancelled in the transfer. A denominator condition on a power witness is a separate matter.

The [endpoint checker](AppendixJ/EndptEval.lean) uses the exact polynomial arithmetic from J.7.3. Its [denominator proof](AppendixJ/EndptParameters.lean) substitutes $u=1+(s-1)/h$ and proves $h$, $s$, and $h-1$ nonzero. For instance, [row 111](AppendixJ/EndptMatch111.lean) uses the [first spatial derivative](AppendixJ/EndptInnerB0.lean) on an arbitrary displacement before restricting the second derivative to the plane.

| Status at this stage | Original rows |
|---|---|
| Proved by Lean | 1, 3, 5, 6, 10, 13, 17, 21, 32, 35, 39, 41, 88, 89, 99, 109, 111, 121, 123, 131, 143, 156, 165, 177, 181 |
| Open, no moving correction | 29, 43, 47, 53, 145, 199 |
| Open, moving correction proved | 44, 51, 56, 113, 178, 179, 190, 192, 212 |

**Inputs at stage 38.** The two groups marked open were the 15 inputs to `Ends.Remaining`. The theorem `Ends.sections` supplies `Radix.Gap.Sections` from these inputs at a simple spectrum. The previous elimination theorem then gives the endpoint test. One needs the relevant normalized orders for the six unmixed points. A geometric progression also requires the positive collision quartics and pole tests. Morrey's interior regularity remains a separate analytic input.

**Checks.** The [targeted record](evidence/checks-stage-38.txt) covers the new standalone modules, [examples](tests/Ends.lean), [kernel replay](tests/ReplayEnds.lean), and [comparison with E4](tests/check_endpoints.py). The latter checks all forty rows externally. It does not discharge the 15 formal inputs. The [stage 37 record](evidence/checks-stage-37.txt) documents the previous standalone and integration audits.

## Stage 37 · From the negative rank exception to a finite local criterion

The first eleven comparisons leave eleven more. They can all be made before choosing either pair of cuts. At the cylindrical point the spatial velocity is radial. Its linear variation away from the radial field and its quadratic variation both enter the second variation of a differentiated equation. Keeping these contributions separate allows the same calculation to be used for the commutators and the spatial derivatives.

| Manuscript | Lean result | Entry point |
|---|---|---|
| J.7.1–3, pp. 200–201 | Compute the quadratic terms of the differentiated equations in the ambient coordinates. | [Radial variation](AppendixJ/QuadVariation.lean), [a differentiated row](AppendixJ/ExactSpatial0_0.lean), and [an angle correction](AppendixJ/ExactMatch79.lean) |
| J.7.3, p. 201 | Identify the remaining eleven rows with the table on the common plane. Arithmetic uses the five nonvanishing factors, with no division by $r-1$. | [Denominators](AppendixJ/ExactDenominator.lean), [evaluation](AppendixJ/ExactEvaluation.lean), and [comparison](AppendixJ/ExactComparison.lean) |
| J.7.3, p. 201 | Deduce the two moving sections. At the exceptional square 11, exchange the planar labels and exclude an oversized component in the reciprocal chart. | [Sections](AppendixJ/ExactTasks.lean) and [exchange](AppendixJ/ExactLines.lean) |
| J.S1, J.S2, and J.7 | Reduce the dimension question to the endpoints and, only for a geometric progression, two additional complex cylinder points. | [Count](AppendixJ/ExactCount.lean) and [equivalence in the paper ring](integration/PaperExact.lean) |

**Rows before the cuts.** These are the original indices in the 214-row list. The eleven rows account for 685 of the 818 numerator terms. The [transcription check](tests/check_minus.py) also checks which rows enter the existing multipliers.

| Use in the two power calculations | Additional rows |
|---|---|
| Both | 47, 49, 56, 178, 179 |
| Only off the progression | 79, 188 |
| Only on the progression | 43, 187, 198, 213 |

**Inputs at stage 37.** Each of the three axes contributes two endpoint representatives. J.7.4 on p. 202 has four endpoint sections with 32 successive powers, including the accompanying order and coefficient conditions. The endpoint elimination is proved. On a geometric progression the middle axis contributes two more representatives. The quartic and pole tests of J.6.5 concern those points. The equivalence with the six or eight local bounds holds without these extra hypotheses. Establishing the bounds themselves still requires work. Morrey's analytic input is separate.

**Checks.** See the [examples](tests/Exact.lean), [kernel replay](tests/ReplayExact.lean), and [verification record](evidence/checks-stage-37.txt). The independent calculation reads existing certificates. No certificate was added or altered.

## Stage 36 · The two sections at the negative rank exception

Choose a point where $G_-=0$ and allow the angle to vary along the cylinder line. Nearby points need not satisfy $G_-=0$. A linear term that vanishes at the chosen angle can therefore persist nearby. The corrections to rows 56, 79, 178, 179, and 213 are polynomial in the varying angle and remove that term before specialization.

| Manuscript | What Lean proves | Entry point |
|---|---|---|
| J.7.3, p. 201 | For the six pivot rows, row 52, and the 22 selected rows, compute the first variation of the actual coframe equations. This retains the coordinate $z_4$. | [First variations](AppendixJ/MinusFirst.lean) |
| J.S5, pp. 200–201 | The angle-dependent combinations have zero first variation, and their lifts belong to the moving ideal. The solved tangent equations hold modulo the maximal ideal times the normal ideal, with the section equations imposed. | [Corrections](AppendixJ/MinusLinear.lean), [lift](AppendixJ/MinusLift.lean), and [graph](AppendixJ/MinusMoving.lean) |
| J.7.3, p. 201 | There is one plane with nine free coordinates. The two choices of cuts give different linear substitutions. At $r=1$ the second imposes $z_2=-z_{15}$. | [Common plane](AppendixJ/MinusUncut.lean) |
| J.7.3 | The 22 numerator forms have both lists of successive powers. The coefficient calculation in the kernel checks exponent bounds and the cleared zero identity. Earlier vanishings are imposed in order. | [Identities](AppendixJ/MinusSparse.lean), [ideal step](AppendixJ/MinusMembership.lean), [off progression](AppendixJ/MinusOpen.lean), and [on progression](AppendixJ/MinusEqual.lean) |
| J.7.3 | A scalar equality on the nine free coordinates supplies the quadratic term on either cut. The graph error has the required normal degree. | [Coefficient test](AppendixJ/MinusComparison.lean) and [relative conclusion](AppendixJ/MinusSections.lean) |
| J.S1 and J.S2 | At a fixed ordered spectrum or uniformly, the reduced hypotheses imply the dimension bound for the paper ideal. | [Hypotheses](AppendixJ/MinusTasks.lean) and [paper adapter](integration/PaperMinus.lean) |

**Inputs at stage 36.** The eleven comparisons listed in stage 37 were the outstanding hypotheses in [the joint theorem](AppendixJ/MinusRequirements.lean).

**Checks.** The [direct comparison](tests/check_minus.py) recomputes the table and verifies its correspondence to both certificates. It runs outside Lean. The [Lean regressions](tests/Minus.lean), [kernel replay](tests/ReplayMinus.lean), and [record](evidence/checks-stage-36.txt) distinguish these roles. No new certificate file is used.

## Stage 35 · The positive rank exception

The moving section in J.7.3 leaves the angle free. At the collision in J.6.5 the angle is fixed and the displacement $z_{15}$ is retained. The first five quadratic eliminations can serve both purposes. The [guide](Progress.pdf#page=112) follows the two arguments in detail.

| Manuscript | What Lean proves | Entry point |
|---|---|---|
| J.5.2, pp. 193–194 and J.7.3, p. 201 | The seven printed rows and the graph give the same linear equations modulo terms of order two. Row 55 recovers the condition lost at the signed root. | [seven_exact](AppendixJ/PlusExact.lean) |
| J.S5, p. 200 and J.7.3, p. 201 | First combine the ordinary corrections to remove their poles. The resulting families retain their normal order while the angle varies. The fixed cuts are $z_4=z_{15}=0$. | [specialize_jet](AppendixJ/PlusJets.lean) |
| J.7.3, p. 201 | Take the squares in the order $z_{13},z_6,z_7+z_{11},z_{11},z_9,z_2$. The last coefficient is a unit times $s-u^2$. This is an independent proof of the section with a permutation of its six readings. | [at_positive and prime_bound](AppendixJ/PlusContact.lean) |
| J.6.5, p. 199 and J.7.3, p. 201 | Carry the angle-dependent forms to the central fibre by a linear change of variables. Five squares force every common zero onto the plane with coordinates $z_2,z_{15}$. This also holds at the poles. | [to_plane](AppendixJ/PlusPlane.lean) |
| J.6.5, p. 199 | For lifted homogeneous quartics, five values of the mixed form and one nonzero evaluation on each axis suffice. A unit ideal on the affine chart and one nonvanishing at infinity also suffice. Both are conditional. | [seven_values and unit_test](AppendixJ/PlusValues.lean), [binary_bound](AppendixJ/PlusLayer.lean) |
| J.S2, pp. 189–192 and J.7, pp. 200–202 | Every oversized component contains a member of an explicit list of twelve representatives, or fourteen on a geometric progression. These cardinalities count candidates, with no assertion that any oversized component exists. | [reduced_incidence and dimension_iff_reduced](integration/PaperPlus.lean) |

**Inputs at stage 35.** The two $G_-$ sections need 14 successive powers. Four endpoint sections need 32. Of the 46, 39 are squares, five are cubes, and two are fourth powers. The corresponding uniform estimates are also required. Only at the middle axis of a geometric progression can there be additional fixed-angle work. [Plus.Collision](AppendixJ/PlusTasks.lean) accepts the existing quartic and pole tests or the binary alternative with its ambient jet membership. Interpolation alone cannot establish that membership. The analytic regularity input to the classification remains separate.

**Checks.** The [regressions](tests/Plus.lean) exercise the first-order equality, the signed root, the collision plane, the local bound, the two cardinals, and the finite-test implication. The [kernel replay](tests/ReplayPlus.lean) checks the new proof terms independently of elaboration. See the [evidence](evidence/checks-stage-35.txt). Earlier entries describe the scope when each stage was completed.

## Stage 34 · The Heisenberg tangent bound and cylinder incidence

Take a positive ordered triple. For the tangent calculation, reverse the labels and put $s=d_2/d_1$, $u=d_0/d_1$, and $h=(s-1)/(u-1)$. Then $0<s<1<u$. The proof covers every choice of $v^2=h-1$ and $w^2=-h$. It uses the same row and column orders as the two selected Jacobian minors.

| Manuscript | Result | Lean source |
|---|---|---|
| G.1.1, pp. 113–115 and J.1.9, pp. 181–182 | At zero spatial velocity the product rule reduces both forcing variations to the same linear map. The resulting derivative is the 56 by 17 Jacobian of the original rows. | [Polarization](AppendixJ/RadixPolar.lean), [forcing](AppendixJ/RadixForce.lean), [matrix identification](AppendixJ/RadixTangent.lean) |
| J.1.9 | The real bivariate determinant identity follows from an exact integer evaluation with proved bounds on the first degree and the sum of absolute coefficients. The earlier progression factorization supplies the other branch. | [Uniqueness](AppendixJ/RadixUniqueness.lean), [determinant bound](AppendixJ/RadixBudget.lean), [triangular product](AppendixJ/RadixEliminate.lean), [identity](AppendixJ/RadixOff.lean) |
| J.1.9 | Lean checks both 14 by 14 selections entry by entry, retains both signs of both square roots, and cancels only proved nonzero factors. The first minor of the actual Jacobian vanishes exactly at $su=1$, where the second minor is nonzero. | [Four coefficients](AppendixJ/RadixScalar.lean), [denominators](AppendixJ/RadixAssemble.lean), [comparisons](AppendixJ/RadixAllColumns.lean), [transport](AppendixJ/RadixBridge.lean), [tangent bound](AppendixJ/RadixMinors.lean) |
| J.S2, pp. 189–192 | Every component of the paper ideal with dimension greater than three contains a nonvertex cylinder reading. The ordered incidence theorem has no minor or section hypothesis. | [paper_cylinder_incidence](integration/PaperRadix.lean) |
| J.3.6, J.S5, and J.7.2, pp. 192 and 200–201 | A single set of eighteen distinct representatives meets all such components. On each line they represent the two endpoints and four rank exceptions. | [Representatives](AppendixJ/RadixRepresentatives.lean), [coverage](AppendixJ/RadixFinite.lean) |
| J.7.4, p. 202 | Three pairwise identities and two univariate combinations restrict a common zero of the three denominator products to $h=0,1,2$. Only the last is admissible. | [Products](AppendixJ/RadixGapData.lean), [pairs](AppendixJ/RadixGapPairs.lean), [combination](AppendixJ/RadixGapFinal.lean), [implication](AppendixJ/RadixGapCover.lean), and [factor comparison](tests/check_endpoint_denominators.py) |
| Theorem 16.1 and J.S1 | For the ordered spectrum the dimension bound is equivalent to the ambient local dimension being at most three at each of the eighteen representatives. | [dimension_iff_eighteen](integration/PaperRadix.lean) |

The statement about eighteen points uses ordinary relative contact in addition to the fixed-angle result. Each point belongs to the original cone. The set varies with the spectrum. The equivalence does not assert any failure of the bound there. The sharper fixed-angle count of J.S4 is a separate problem.

**Remaining proof.** The new [ordered_dimension_from_powers](integration/PaperRadix.lean) takes [Radix.Tasks](AppendixJ/RadixFinite.lean) as its sole mathematical input before the spectrum hypotheses. At one spectrum [Sweep.Required](AppendixJ/SweepSplit.lean) separates the two extreme axes from the middle one. Only the middle axis on a geometric progression needs the collision tests. Three rank sections and four endpoint sections account for 52 further power memberships. The quartics and the two possible poles are additional calculations. The classification also uses Morrey's interior regularity.

**Verification.** The [regressions](tests/Radix.lean) include spectra below, on, and above the progression. The [proof-term replay](tests/ReplayRadix.lean) checks the two standalone groups separately or together. The [coframe check](integration/check.sh) audits the original ideal and replays the adapter. The [record](evidence/checks-stage-34.txt) distinguishes the fresh checks from the earlier classification evidence. The registered scripts, data, and receipts are unchanged.

## Earlier stages

The following entries preserve the assumptions at the time of each check. Use the stage 42 account and the current interface table for the remaining inputs.

## Stage 33 · Ordinary contact and the progression determinant

[Theorem paper_six_directions](integration/PaperSweep.lean) applies to the original seventeen-coordinate ideal for any positive strictly ordered spectrum. It bounds the local affine dimension between two and three at every cylinder point outside six explicit directions per projective line. In the chart obtained by moving the axis to position 2, these are zero, infinity, and the four roots of $a^2=\pm(s-u)/(s(u-1))$. Lean proves the six directions are distinct. The theorem leaves the upper bound there undecided. The proof combines fixed-angle separation with the relative section lemma. The independent refinement in J.S4 remains separate.

| Printed location | What is proved | Lean source |
|---|---|---|
| J.7.1 and J.S5, pp. 200–201 | Varying the angle recovers the required order in the normal variables even over a quotient with nilpotents. The seven pivot equations give the linear graph to this order. | [Specialization](AppendixJ/SweepSpecialize.lean), [filtration](AppendixJ/SweepFiltration.lean), and [graph](AppendixJ/SweepLinear.lean) |
| J.5.2 and J.7.2, pp. 193–194 and 201 | The same two cuts and the same six readings as in J.7.2 suffice for every ordinary angle. Moving $z_9$ from second to fifth gives six square identities without an extra denominator. | [Permutation](AppendixJ/SweepLayout.lean), [squares](AppendixJ/SweepSquares.lean), [weights](AppendixJ/SweepWeights.lean), and [section](AppendixJ/SweepRelative.lean) |
| J.S3 and J.S5, pp. 193–195 and 200 | A component of dimension above three misses a point of the line. Ordinary contact would force the opposite conclusion. The resulting list works simultaneously for every component. | [Contact](AppendixJ/SweepContact.lean), [count](AppendixJ/SweepCount.lean), [axes](AppendixJ/SweepLine.lean), and [components](AppendixJ/SweepAmbient.lean) |
| J.1.9, pp. 181–182 | All 196 entries of the reordered polynomial matrix agree with the cleared progression matrix. The lower triangle of a product gives the determinant over the integers in one variable. Specialization gives the factorization and its sign for $u>1$. | [Elimination](AppendixJ/SweepEliminate.lean), [triangular matrices](AppendixJ/SweepTriangular.lean), [identity](AppendixJ/SweepProgression.lean), and [transfer](AppendixJ/SweepMinor.lean) |
| J.6.5 and J.7.3–4, pp. 199 and 201–202 | Among the six orders at a fixed spectrum, a collision requires the middle axis and a geometric progression. The global dimension implication accepts tests restricted to that spectrum. | [Orders](AppendixJ/SweepLabels.lean), [split](AppendixJ/SweepSplit.lean), [tests](AppendixJ/SweepTests.lean), and [dimension](AppendixJ/SweepFixed.lean) |

### Inputs still needed for the classification

For J.S2, one compatible pair of roots with the selected Jacobian entries suffices at each ordered spectrum. The progression determinant is proved for the cleared matrix. Its identification with the selected derivatives remains an input. Away from the progression the other determinant must also be shown to be nonzero. The full two-variable formula suffices.

For J.S1, [ordered_dimension_from_sweep](integration/PaperSweep.lean) also assumes the residual section tests. Three relative rank sections and four endpoint sections account for 52 successive powers in the printed calculations. Regularity, endpoint elimination, the quartics on the positive collision, and the two pole cases also matter. The ordinary part of $E_4$ is covered. The proof uses another order of the readings and leaves the registered multipliers unchanged. Morrey’s regularity theorem is a separate input to the final classification.

The [examples](tests/Sweep.lean) include two points of $E_4$. At $(5,3,1)$ a printed denominator vanishes and the six squares apply. At $(16,4,i/2)$ the positive rank exception prevents that use of the ordinary chart. See the [kernel replay](tests/ReplaySweep.lean), [growth table](evidence/growth.tsv), and [audit record](evidence/checks-stage-33.txt).

## Stage 32 · The ordinary fixed section and local theorem J.S3

[Theorem paper_finite_exceptional_set](integration/PaperThird.lean) applies to the original ideal at any positive ordered simple spectrum, with no unit-product assumption. On each of the three projective cylinder lines it gives at most 38 possible exceptions to the local affine bound of three. The set depends on the spectrum and the axis. It works simultaneously for every component. The proof uses the independent cut in both planar orders.

| Printed location | What is proved | Lean source |
|---|---|---|
| J.2.9 and J.5.2, pp. 188 and 193–194 | A third variation after removing radial motion uses the first three orders of the spatial field. Three directions suffice for the pure cubic calculation. | [Variation](AppendixJ/ThirdVariation.lean), [family](AppendixJ/ThirdFamily.lean), and [Taylor coefficients](AppendixJ/ThirdTaylor.lean) |
| J.5.2 | A common second displacement corrects all six equations. Each binary cubic agrees identically with the table, before taking the weighted sum or reducing by the conic. | [Arc](AppendixJ/ThirdArc.lean), [row 192](AppendixJ/ThirdGraph192.lean), and [profiles](AppendixJ/ThirdProfiles.lean) |
| J.5.2–4, pp. 193–195 | Every prime containing the finite ideal and having transcendence degree above three misses a point on the line. At a nonzero finite contact the squared parameter is on a list of size at most 20. | [Fixed section and separation](AppendixJ/ThirdOrdinary.lean) and [factors](AppendixJ/ThirdAngles.lean) |
| J.5.4 and Table 23, p. 195 | Interchanging planar labels preserves the common eight factors up to units. On the positive simple locus the two values of the auxiliary pivot cannot both vanish. | [Exchange](AppendixJ/ThirdExchange.lean), [elimination](AppendixJ/ThirdSwap.lean), and [two orders](AppendixJ/ThirdCharts.lean) |
| J.2.1, J.3.6, and J.S3, pp. 182, 192, and 193–195 | A cylinder point on a graded component gives a differential orbit. The bound applies to every component through the point and hence to the ambient local ring. | [Orbit](AppendixJ/ThirdOrbit.lean), [three axes](AppendixJ/ThirdAxes.lean), [component](AppendixJ/ThirdAmbient.lean), and [paper ideal](integration/PaperThird.lean) |
| J.7.2–4 and J.6.5, pp. 201–202 and 199 | With one order the ordinary moving test needs at most 18 squared values. With a generating frame, 16 suffice. In either case the two rank losses are treated separately. | [Rank losses](AppendixJ/ThirdRanks.lean), [relative tests](AppendixJ/ThirdMoving.lean), [finite tests](AppendixJ/ThirdBound.lean), and [frame tests](AppendixJ/ThirdFrame.lean) |

### Where the hypotheses enter

The [binary identities](AppendixJ/ThirdProfiles.lean) require the simple spectrum and $a\ne0$, $pa^2\ne\pm1$, where $p=s(u-1)/(s-u)$. They do not require a chosen root of the conic. Normalizing its leading coefficient uses $D(a^2)\ne0$. The common pivots, the auxiliary pivot, and the two obstruction factors enter the subsequent isolation argument.

For [one planar order](AppendixJ/ThirdAngles.lean), the common product of degree 18 in $b=a^2$ is multiplied by the extra quadratic $J'$. For the actual cylinder, swapping the labels sends $(s,u,b)$ to $(1/s,u/s,1/b)$. The resultant of the two extra quadratics after clearing units is nonzero. This proves the bound of $2\cdot18+2=38$ projective points, including the endpoints. The [coordinate](AppendixJ/ThirdAxes.lean) is the ratio of active coefficients after moving the axis to position 2. This relabeling uses the reciprocal ratio on axes 0 and 1. A separate calculation on the cubic divisor is needed for the refinement to 32 in J.S4.

The [ordinary list in the paper frame](AppendixJ/ThirdShort.lean) has degree 16 after setting aside the two linear rank factors. The [ordered bound](integration/PaperThird.lean) uses this restriction through §J.7. For primes of the finite equations alone the single-order list still gives degree 18 after the same separation. These are uniform upper bounds for each fixed spectrum. The roots need not all be distinct. Both square roots of each nonzero value must be retained. There are four nonzero moving cases, four endpoint choices, the quartic collision, and its poles. The two Heisenberg determinants and selected Jacobian comparisons remain independent inputs for incidence. Morrey’s regularity is separate. No new registered certificate is needed.

See the [regressions](tests/Third.lean), [kernel replay](tests/ReplayThird.lean), and [audit record](evidence/checks-stage-32.txt).

## Stage 31 · The six quadratic forms and the bending of the graph

The numbering of the 214 equations and the 17 coordinates starts at zero. The section here is the independent fixed-angle section of J.5.2 with $z_4=0$. The chart requires the simple spectrum and $a\ne0$, $pa^2\ne\pm1$, where $m=(u-1)/(s-u)$ and $p=sm$.

| Printed location | What is proved | Lean source |
|---|---|---|
| J.2.9 and J.5.2, pp. 188 and 193–194 | The full second variation of the commutator on the final coordinate gives row 53. Rows 80, 113, and 192 are derivatives of equations 7, 18, and 44. | [53](AppendixJ/TransCommutator53.lean), [80](AppendixJ/TransDerivative80.lean), [113](AppendixJ/TransDerivative113.lean), and [192](AppendixJ/TransDerivative192.lean) |
| J.5.2, pp. 193–194 | After the pivot corrections the four forms agree with their columns on every displacement. With 32 and 35 these give the whole table. | [53](AppendixJ/TransComparison53.lean), [80](AppendixJ/TransComparison80.lean), [113](AppendixJ/TransComparison113.lean), [192](AppendixJ/TransComparison192.lean), and [table](AppendixJ/TransGraph.lean) |
| J.5.2 | For arbitrary multipliers order at least three on the graph is equivalent to the five column cancellations. The proposed multipliers satisfy these when $D(a^2)\ne0$. | [graph_iff and third_order](AppendixJ/TransGraph.lean) |
| J.5.2 | Five pivot quadratics vanish identically on the plane. Rows 40 and 44 determine coordinates 5 and 8 of the graph correction. All other coordinates of this correction vanish there. | [five_zero](AppendixJ/TransPlane.lean), [loads](AppendixJ/TransLoads.lean), [two_columns](AppendixJ/TransBend.lean), and [graph_bend](AppendixJ/TransDisplacement.lean) |
| J.5.2 and J.S3, pp. 193–195 | Equality of the two remainders suffices. For distinct roots compare two values. For a double root compare a value and a derivative. | [multiple_iff and repeated](AppendixJ/TransConic.lean), [PlaneTest and plane_iff](AppendixJ/TransRemainder.lean), and [ChecksF](AppendixJ/TransBound.lean) |
| J.S1, pp. 175 and 202, and Theorem 16.1, p. 50 | The shorter fixed-angle input, with the other inputs unchanged, implies the original dimension bound. | [ordered_dimension_from_transverse](integration/PaperTransverse.lean) |

The unrestricted variations are necessary because the derivative of a spatial field can carry a tangent vector outside the cut. The modules beginning with TransCoefficient through the bracket, force, gradient, and transport computations keep the ambient coordinates. TransRestrict applies the tangent map only after differentiation. The scalar reductions in these files use ring identities and explicit multiples of the inverse relations. No output of a symbolic calculation is taken as an axiom.

For the six corrected equations the earlier [Profiles](AppendixJ/BalanceBridge.lean) criterion now requires only the six binary cubics. There is also a shorter route. On the plane let $P$ be the cubic of the weighted sum and $P_0$ its counterpart in the explicit table. The difference may be any linear multiple of $x^2+Bxt+Ct^2$. The two residual coefficients of $xt^2$ and $t^3$ must vanish. This condition is equivalent to [Polar.Pairings](AppendixJ/PolarWitness.lean) on the stated chart for these multipliers. It suffices for separation under regularity and the auxiliary nonvanishing assumption. The general span criterion still allows different multipliers.

The [exact comparison](tests/check_transverse.py) evaluates the two-coordinate solution in the four interpolation directions, tests the full linear system, and recovers both desired coefficients independently of Lean. The two cubic equalities are open in Lean. Neither the eight relative sections nor the quartic collision is covered by this calculation. The two determinant identities and the selected entries remain inputs as well.

See the [examples](tests/Transverse.lean), [kernel replay](tests/ReplayTransverse.lean), and [audit record](evidence/checks-stage-31.txt).

## Stage 30 · The cubic coefficients and the two tangent minors

### From the coframe to the six equations

All indices below start at zero. The section is the ordinary independent section of J.5.2. Write $m=(u-1)/(s-u)$, $p=sm$, $W=z_7+z_{11}$, and $T_*=2az_{11}+z_{15}$. The stage 29 vector is unchanged. The regular chart for its use includes the nonvanishing of the auxiliary factor `Angle.alt`.

| Printed location | Lean result | What is now proved |
|---|---|---|
| J.2.9 and J.5.2, pp. 188 and 193–194 | [Balance.axial](AppendixJ/BalanceAxial.lean), [Balance.at35](AppendixJ/BalanceSeed.lean), and [Balance.square32 and square35](AppendixJ/BalanceCoframe.lean) | The two axial derivatives have the stated quadratic profiles on the full tangent space of the section. |
| J.5.2, pp. 193–194 | [Balance.five_iff](AppendixJ/BalanceSum.lean) and [Balance.all_directions](AppendixJ/BalanceModel.lean) | For the explicit tables, 28 quadratic tests are equivalent to five column cancellations. Lean proves all five for the displayed vector. |
| J.5.2, pp. 193–194 | [Balance.reduced and combine](AppendixJ/BalanceCombination.lean), [Balance.cubic](AppendixJ/BalanceModel.lean), and [Balance.model_succeeds](AppendixJ/BalanceDomain.lean) | After subtraction of multiples of the conic, the first quadratic column cancels again. Row 192 supplies the two remaining coefficients. These give the required slope and a nonzero amplitude. |
| J.S3, pp. 193–195 | [Balance.pairings](AppendixJ/BalanceBridge.lean) and [Balance.separation](AppendixJ/BalanceBound.lean) | The remaining coefficient comparisons suffice for the original 30 scalar equalities and the missing point on the cylinder line. |
| J.1.9, pp. 181–182 | [Balance.transport_det](AppendixJ/BalanceDet.lean), [Balance.off_factor](AppendixJ/BalanceCancelRoots.lean), and [Balance.identities](AppendixJ/BalanceMinors.lean) | Entry comparisons and two cleared polynomial identities suffice for both original determinant identities at every ordered positive spectrum and both signs of each root. |
| Theorem 16.1, p. 50, and J.S1, pp. 175 and 202 | [ordered_dimension_from_balance](integration/PaperBalance.lean) | The new sufficient inputs imply the dimension bound in the main classification ring. The conclusion remains conditional. |

In [the table](AppendixJ/BalanceTable.lean) the five products are
$$
 z_9(az_6-3mW),\qquad z_9T_*,\qquad z_{13}z_6,\qquad z_{13}W,\qquad z_{13}T_*.
$$
To prove [Balance.Profiles](AppendixJ/BalanceBridge.lean), match the remaining four quadratic rows (53, 80, 113, and 192) on the 28 probes and the four binary coefficients of each of the six rows. This sufficient route gives 136 scalar comparisons if expanded individually. It preserves the weaker span test and its equivalence from stage 29. The [external comparison](tests/check_balance.py) recomputes all 168 quadratic coefficients and all 24 binary coefficients in characteristic zero, including the second displacement of the graph.

### The two determinant calculations

For $h=(s-1)/(u-1)$, the [ordinary matrix](AppendixJ/BalanceMatrixOff.lean) has entries in $\mathbb Z[h,u]$. The [progression matrix](AppendixJ/BalanceMatrixOn.lean) uses $h=-1/u$ and has entries in $\mathbb Z[u]$. The row and column products of root factors are respectively $v^7w^6$ and $v^6w^8$ in the first calculation, and both $v^6w^6$ in the second. Lean recovers the original constants and characters using $w^2=-h$. The [chamber homogenization](AppendixJ/BalanceChamber.lean) removes $1/s$ in the two-variable target.

[Balance.Comparisons and Balance.Determinants](AppendixJ/BalanceMinors.lean) are inputs. The former matches the selected entries on the applicable domain. The latter asks for two division-free polynomial identities. The [external check](tests/check_minors.py) reads the matrix literals, reconstructs the 56 by 17 Jacobian from the archived equations, compares both selections, and computes both determinants by exact polynomial division. This remains separate from the [original replay](tests/check_jet_replay.py) with its own denominator choices. Neither script supplies a Lean proof.

### How many other sections?

[Guide pages 80–81](Progress.pdf#page=80) distinguish the eight [relative sections](AppendixJ/SectionLayouts.lean) of J.7.2–4 from the separate fixed-angle collision of J.6.5. The eight have 58 successive power targets, namely 51 squares, five cubes, and two fourth powers in ideals of quadratics. This counts positions in the sequences, irrespective of alternative witnesses or denominator coverage. Only the positive-sign collision requires three actual quartic initial equations from the 700 equations, plus isolation tests at two possible poles. The two characteristic-zero sixth-layer calculations were repeated independently. The main Lean project and registered certificates are unchanged.

See the [eight examples](tests/Balance.lean), the [kernel replay](tests/ReplayBalance.lean), and the [audit record](evidence/checks-stage-30.txt).

## Stage 29 · A finite test for the cubic on the independent section

On the chart of stage 28, assume also $D(a^2)\ne0$ for the division by the conic coefficient. The six pivot corrections tabulated below in [stage 28](#linear-corrections-to-use-for-the-cubic) are now proved. They do not use this extra condition. All equation indices start at zero.

| Printed location | Lean result | What it proves |
|---|---|---|
| J.2.9 and J.5.2, pp. 188 and 193–194 | [Polar.six_order](AppendixJ/PolarRows.lean) and [Polar.replace_corrections](AppendixJ/PolarConic.lean) | The corrected equations 32, 35, 53, 80, 113, and 192 start in degree two on the ambient cut. Fixing the six coefficients fixes the combined polynomial whenever its differential vanishes, even with arbitrary pivot corrections. |
| J.5.2, pp. 193–194 | [Polar.bend_graph and Polar.cubic_reading](AppendixJ/PolarReadings.lean) | If the graph on a direction is $\lambda v+\lambda^2w+\cdots$, then $w$ is obtained from the seven pivot quadratics. A corrected equation with quadratic and cubic parts $Q$ and $C_3$ contributes $C_3(v)+Q(v+w)-Q(v)-Q(w)$ in degree three. |
| J.5.2, pp. 193–194 | [Polar.test_quadratic](AppendixJ/PolarDirections.lean), [Polar.readPlane_spec](AppendixJ/PolarBinary.lean), and [Polar.criterion](AppendixJ/PolarDivision.lean) | The seven axes and 21 pairwise sums test cancellation on the whole graph in degree two. Four evaluations on the plane then suffice for the cubic comparison. Division by the conic determines the necessary scale and linear multiple of corrected row 55. |
| J.S3 and J.5.2–4, pp. 193–195 | [Polar.cubic_iff](AppendixJ/PolarEquivalence.lean) and [Polar.separation](AppendixJ/PolarBound.lean) | The preceding cubic hypothesis is equivalent to a test in $\mathbb C^6$. Given this test at the required regular angles, an oversized component misses a point of the cylinder line. |
| Theorem 16.1, p. 50, and J.S1, pp. 175 and 202 | [ordered_dimension_from_polar](integration/PaperPolar.lean) | The dimension implication uses the new test, the two Heisenberg determinant identities, and the quartic, pole, endpoint, and moving-section inputs. |

### Which scalar identities are still needed?

For each equation reduce the binary cubic by $x^2+Bxt+Ct^2$. Call the two resulting coefficient rows $U,V\in\mathbb C^6$, in the order $xt^2,t^3$. Let $S$ be the span of the 28 quadratic rows and $V-kU$. The exact condition is $U\notin S$. The [separation argument](AppendixJ/PolarSeparation.lean) uses the quotient by $S$, so no predetermined minor has to survive specialization. The [finite system](AppendixJ/PolarSystem.lean) uses complex bilinear pairings.

The [independent check](tests/check_polar.py) constructs the rows from the archived circuit and solves for a vector annihilating $S$ and taking value one on $U$. It checks the final denominators, the normalized vector against the 49-term calculation, and all scalar identities. This is external evidence. Lean proves equivalence and the implication to the dimension estimate, with [Polar.Test](AppendixJ/PolarReadings.lean) still an input. See the [ten examples](tests/Polar.lean), [kernel replay](tests/ReplayPolar.lean), and [verification record](evidence/checks-stage-29.txt).

### A polynomial solution to verify

The auxiliary solution with coefficient 1 at row 192 may involve rational functions. Multiply it by $18a(u-1)(s-u)g_- A J$, where $A$ denotes the alternative pivot factor `Angle.alt` and all angle polynomials are evaluated at $a^2$. The [six resulting polynomials](AppendixJ/PolarVector.lean) form a vector $b$. The optional script reads the literal expressions and verifies the factorization against the auxiliary solution.

Set $F=a^2D^2$, $G=-144(u-1)^2(s-u)g_+ A J$, and $H=u(s-1)a^2L$. Thus $k=N/H$ in the notation of [AngleIdentities](AppendixJ/AngleIdentities.lean). The [30 equalities](AppendixJ/PolarWitness.lean) require the 28 quadratic pairings to vanish and
$$
 F\langle b,U\rangle=GH,\qquad F\langle b,V\rangle=GN.
$$
Lean proves $F,G,H$ are nonzero at the required angles and derives the cubic criterion from these equalities. The [exact calculation](tests/check_polar.py) verifies the 30 equalities outside Lean. This is a sufficient solution. The equivalence theorem permits every vector passing the test.

## Stage 28 · The conic on the independent section

Use the cuts $z_0=z_1=z_4=0$ and the chart of stage 27 below. Write $t=z_{15}$, $x=z_2$, $M=(u-1)/(s-u)$, $p=sM$, and $r=pa^2$. The normalized squared stretches $s,1,u$ are real, pairwise distinct, and nonzero. The mixing parameter $a$ may be complex and $a(r-1)(r+1)\ne0$.

| Printed location | Lean result | What it proves |
|---|---|---|
| J.2.9 and J.5.2, pp. 188 and 193–194 | [Correction](AppendixJ/PencilCorrection.lean), [first variations](AppendixJ/PencilLinear.lean), and [cancellation](AppendixJ/PencilFlat.lean) | Subtracting the indicated multiples of rows 40 and 44 from 51, 55, and 178 kills the value and the differential in the ambient space. The coefficients appear in the table under stage 27. |
| J.5.2, pp. 193–194 | [Second variations](AppendixJ/PencilHigher.lean), [restrictions](AppendixJ/PencilRestriction.lean), and [three comparisons](AppendixJ/PencilProfiles.lean) | Row 51 gives $32(r-1)(z_{11}+t/(2a))^2/p$ modulo the earlier relations. On their common zeros $z_{11}=-t/(2a)$ and $z_7=t/(2a)$. The two remaining rows isolate $z_9^2$ and the binary quadratic. |
| J.5.2, pp. 193–194 | [Pencil.independent_section](AppendixJ/PencilSupport.lean) and [Pencil.zeros_iff](AppendixJ/PencilZeros.lean) | The same nine quadratic forms satisfy the five successive square identities. Their common zeros are exactly $(x,0,t/(2a),0,-t/(2a),0,t)$ with $H_0x^2+2xt+H_2t^2=0$ in the notation of guide p. 69. The unnormalized statement includes $D(a^2)=0$. |
| J.S3 and J.5.2–4, pp. 193–195 | [Pencil.Cubic and Pencil.separation](AppendixJ/PencilBound.lean) | The ordinary independent section needs only the corrected cubic as input. Its six rows must cancel through degree two on the whole section. The degree-three term must have the prescribed restriction to the plane. |
| Theorem 16.1, p. 50, and J.S1, pp. 175 and 202 | [ordered_dimension_from_pencil](integration/PaperPencil.lean) | The ordered dimension implication also takes the two Heisenberg determinant identities and the quartic, pole, endpoint, and moving-section inputs. |

The zero-set equivalence concerns the nine leading forms. It does not assert that every such displacement lifts to a deformation or that the list is complete in eight variables. The correction of row 55 is fixed in the cubic comparison. Corrections for its six other rows, their six coefficients, and the linear multiple of row 55 are still quantified in [Pencil.Cubic](AppendixJ/PencilBound.lean).

The larger identities use explicit polynomial multiples of inverse relations. Symbolic arithmetic with SymPy helped find these multipliers. Lean checks the displayed combinations by ordinary ring arithmetic. Replaying the proofs requires no symbolic algebra program. The [separate exact check](tests/check_pivot_rows.py) reproduces the nine comparisons and the 49 nonzero terms of the normalized cubic. It contributes no hypotheses to the quadratic theorem. See the [seven examples](tests/Pencil.lean) and [verification record](evidence/checks-stage-28.txt).

### Linear corrections to use for the cubic

The independent check now compares the solution of the linear equations with these explicit coefficients. Stage 29 proves them in Lean. Before substituting the tangent graph, subtract $\sum_j b_{ij}P_j$ from each translated row $P_i$ on the cut. Use the unscaled rows. Put $T=(p+1)/(r-1)$ with $M,p,r$ as above. The coefficients at 40 and 44 all vanish.

| $i$ | $b_{i,0}$ | $b_{i,7}$ | $b_{i,18}$ | $b_{i,52}$ | $b_{i,79}$ |
|---|---:|---:|---:|---:|---:|
| 32, 35, 53 | $0$ | $0$ | $0$ | $0$ | $0$ |
| 80 | $12a$ | $-5a$ | $2$ | $0$ | $0$ |
| 113 | $-4(2a^2+3M)$ | $17M$ | $-7a$ | $4M$ | $-3M$ |
| 192 | $8T(2r+1)$ | $-T(31r+17)/2$ | $0$ | $-T(3r+1)$ | $T(5r+3)/2$ |

These coefficients remove the linear terms of the six individual rows. A further linear combination must remove the quadratic terms in all seven free variables. The multiple of corrected row 55 enters only after that cancellation.

## Stage 27 · The first six quadratics

On the independent section of J.5.2, Lean derives the quadratic terms of rows 156, 28, 41, 76, 109, and 110 without any external coefficient assumptions. Write $M=(u-1)/(s-u)$ and $r=sa^2M$. The spectrum is simple, the mixing parameter $a$ can be complex, and $a(r-1)(r+1)\ne0$. The cuts are $z_0=z_1=z_4=0$. See the [audit](evidence/checks-stage-27.txt) and [eight examples](tests/Quadratics.lean).

| Printed location | Lean result | Scope |
|---|---|---|
| J.2.9 and J.5.2, pp. 188 and 193–194 | [Second variation](AppendixJ/QuadVariation.lean), [Taylor comparison](AppendixJ/QuadTaylor.lean), and [restriction](AppendixJ/QuadMatch.lean) | The radial part of each spatial derivative is removed before computing the full second variation. Terms of order three are discarded after the quadratic part is identified. |
| J.5.2, pp. 193–194 | [Row 156](AppendixJ/QuadSquare.lean) | The second derivative in the third spatial direction gives a nonzero multiple of $z_{13}^2$ on the seven-variable tangent graph. |
| J.5.2, pp. 193–194 | [Four related derivatives](AppendixJ/QuadMiddle.lean), [row 41](AppendixJ/QuadExtra.lean), and [the six comparisons](AppendixJ/QuadSix.lean) | The commutator in row 41 retains the quadratic variation of the spatial velocity. The five middle equations are compared modulo $z_{13}$ after differentiation. |
| J.5.2, pp. 193–194 | [Ideal membership](AppendixJ/QuadConsequences.lean) and [the converse](AppendixJ/QuadSupport.lean) | The ideal of these six forms contains $z_{13}^2$, $z_6^4$, and $(z_7+z_{11})^4$. Its zero set is exactly $(x,0,-\ell,b,\ell,0,t)$ in the seven free coordinates. Further equations can restrict those four parameters. |
| J.S3 and J.5.2–4, pp. 193–195 | [Preserving the cubic](AppendixJ/QuadSplice.lean) and [separation](AppendixJ/QuadBound.lean) | The six equations have vanishing differentials before restriction. They need no subtraction of the pivot equations. Choosing zero corrections for them leaves the cubic combination unchanged. |
| Theorem 16.1, p. 50, and J.S1, pp. 175 and 202 | [ordered_dimension_from_quadratics](integration/PaperQuadratic.lean) | This implication takes the two determinant identities and Quadratic.AllChecksQ. The ordinary independent section still requires three quadratic comparisons and the corrected cubic. The collision, pole, moving, and endpoint tests remain. Morrey’s principle enters separately. |

The independent section suffices for this part of the dimension argument. The eight-variable completeness statement in J.5.2 remains outside this Lean proof. The [external exact calculation](tests/check_pivot_rows.py) checks all nine quadratics and the 49-term cubic. The main Lean sources, registered calculations, and receipts are unchanged.

### Corrections for the three remaining rows

The optional [exact check](tests/check_pivot_rows.py) gives the following starting point for the next Lean proofs. Write $p=sM$, $h=(s-1)/(u-1)$, and $r=pa^2$. On the cut subtract $b_{40}P_{40}+b_{44}P_{44}$ from the translated row $P_i$. These coefficients refer to the unscaled rows. The calculation checks both the full linear cancellation and agreement with the projected quadratics. It supplies no Lean premise.

| $i$ | $b_{40}$ | $b_{44}$ |
|---|---|---|
| 51 | $0$ | $1/p$ |
| 55 | $u(r-1)^2/(2as(r+1))$ | $(5r^2+10r+1)/(2aph(r+1))$ |
| 178 | $(-r^2+6r+11)/(4(r+1))$ | $-(r-1)^2/(4(p+1)(r+1))$ |

The denominators require no extra angle exclusion since $p+1=u(M+1)=uhM$.

## Stage 26 · The graph through a cylinder

On the independent section of J.5.2, Lean now proves the six linear comparisons left open at stage 25. Together with row 0 they determine all seven linear parts. The proof also constructs an admissible graph for the cubic test. The [ordered dimension theorem](integration/PaperNormal.lean) remains conditional. The [audit record](evidence/checks-stage-26.txt) and [eight examples](tests/Normal.lean) give the scope of this check.

| Printed location | Lean result | Scope |
|---|---|---|
| J.2.9 and J.5.2, pp. 188 and 193–194 | [Scale variation](AppendixJ/NormalLinear.lean), [spatial velocities](AppendixJ/NormalTransport.lean), and [differentiated equations](AppendixJ/NormalMotion.lean) | The spatial fields at the cylinder are multiples of the weighted Euler field. Subtracting that motion gives the variation without computing a Hessian. The off-section term $-8aM z_4$ in row 7 is retained when deriving row 79. |
| J.5.2, pp. 193–194 | [Six variations](AppendixJ/NormalSix.lean), [Taylor comparison](AppendixJ/NormalTaylor.lean), and [full_trace](AppendixJ/NormalTrace.lean) | The linear terms agree modulo the cuts and the square of the displacement ideal for every complex $a$ at a simple spectrum. The three scalings are those of rows 40, 44, and 52. |
| J.5.2, pp. 193–194 | [Invertibility](AppendixJ/NormalInverse.lean), [correction](AppendixJ/NormalColumns.lean), and [every_order](AppendixJ/NormalIteration.lean) | For $r=sa^2(u-1)/(s-u)$ the graph construction requires $a(r-1)(r+1)\ne0$. Each correction preserves the cuts and the free coordinates. After $k$ corrections the seven equations vanish modulo the $(2+k)$th power of the free-coordinate ideal. No convergence is assumed. |
| J.5.2–4 and J.S3, pp. 193–195 | [Independence of the lift](AppendixJ/NormalHigher.lean) and [separation](AppendixJ/NormalBound.lean) | The first correction already suffices for the cubic. Given the higher comparisons, an oversized prime component of the finite system misses a point of the line. |
| Theorem 16.1, p. 50, and J.S1, pp. 175 and 202 | [ordered_dimension_from_normal_rows](integration/PaperNormal.lean) | The remaining hypotheses are the two determinant identities and Normal.AllTests. The latter retains the corrected quadratics and cubic, collision quartics, exceptional pole tests, moving section, and endpoint calculations. Morrey’s principle enters separately. |

The argument works directly on $z_4=0$. It does not prove completeness of the eight-variable system. The [exact comparison](tests/check_pivot_rows.py) reproduces the 49 nonzero terms of the normalized cubic on the independent cut. This remains an external check. The main Lean sources and the registered calculations are unchanged.

## Stage 25 · The two remaining displacements on a fixed section

The [ordered dimension theorem](integration/PaperPivot.lean) replaces the ordinary fixed-section hypothesis of stage 24 by comparisons of Taylor coefficients. The two Heisenberg determinant identities, the quartics and pole tests at the collision, and the relative and endpoint tests are unchanged. The bound in Theorem 16.1 remains open. See the [audit record](evidence/checks-stage-25.txt).

| Printed location | Lean result | What remains |
|---|---|---|
| J.2.9 and J.5.2, pp. 188, 193–194 | [The first row](AppendixJ/PivotLift.lean) follows from the actual coframe equation by evaluating it in a square-zero extension. From the [seven linear parts](AppendixJ/PivotProfiles.lean) Lean [solves for seven displacements](AppendixJ/PivotGraph.lean) on the independent cut. | Identify the other six linear parts in the translated equations, at indices 7, 18, 40, 44, 52, and 79. |
| J.5.2, pp. 193–194 | Given the [nine quadratic comparisons](AppendixJ/TiltProjection.lean), Lean proves the [successive squares](AppendixJ/TiltPowers.lean) and identifies the normalized conic. | Construct the linear corrections and verify the specified quadratic coefficients. |
| J.5.2–3, pp. 193–194 | [Approx.transfer](AppendixJ/PivotSecond.lean) proves that checking the quadratic graph correction against the seven pivots suffices at cubic order. The [assembly](AppendixJ/TiltAssembly.lean) supplies the previous CubicData. | Supply the graph correction and cubic comparison. Cancel the quadratic terms on the whole seven-variable cut before restricting to the plane. |
| J.S3, pp. 193–195 | [Pivot.missing_point](AppendixJ/PivotBound.lean) uses the good angle to prove that an oversized prime component of the finite system misses a point of the cylinder line, given the fixed-section comparisons. | Prove those comparisons uniformly. The result suffices for separation and does not treat the other local charts. |

The proof on $z_4=0$ keeps $z_9$ until the end. Row 156 first controls $z_{13}$. Rows 28, 41, 76, 109, and 110 form a [five by five system](AppendixJ/TiltBlock.lean). Row 51 gives the next square after eliminating $z_6$. The square of $z_7+z_{11}$ supplies the other tilt. Finally [rows 55 and 178](AppendixJ/TiltPencil.lean) cancel the same conic, leaving a nonzero multiple of $z_9^2$. This order requires no further exclusion of angles.

The [optional calculation](tests/check_pivot_rows.py) recomputes the comparisons in characteristic zero using the archived circuit, including the quadratic cancellation among rows 32, 35, 53, 80, 113, and 192. Its binary forms agree with the archived B, C, and k. The calculation is external. This proof uses only necessary equations on the independent cut. It does not assert completeness in eight variables.

## Stage 24 · From polynomial identities to the local bounds

The theorem [ordered_dimension_from_polynomials](integration/PaperPolynomial.lean) reaches the original dimension statement with two hypotheses. The Heisenberg determinants are unchanged. The new cylinder hypothesis [Section.AllSpectra](AppendixJ/SectionTests.lean) quantifies over normalized positive simple spectra in any labeling. It asks for polynomial calculations before choosing any component. These sufficient tests can require more than the component-specific inputs of stage 23.

| Printed location | Proof in Lean | Scope |
|---|---|---|
| J.5.3–4, pp. 194–195, Table 23 | [Factors](AppendixJ/AngleFactors.lean), [identities](AppendixJ/AngleIdentities.lean), [literal forms](AppendixJ/AngleForms.lean), [binary equations](AppendixJ/AngleObstruction.lean) | All leading coefficients survive specialization. Lean proves the discriminant and the common-root obstruction with the normalizations used for B, C, and k. |
| J.S3, pp. 193–195 | [Selection](AppendixJ/AngleSelection.lean), [input](AppendixJ/AngleInput.lean) | Lean constructs a good angle for the independent test and covers the two extra pivots. The degree-18 test leaves at most 38 candidates. The degree-15 count of 32 leaves the cubic divisor to a separate argument. These statements concern the binary test. The necessary initial forms still have to be obtained from the actual rows. |
| J.5.5–J.6.2, pp. 196–197 | [Collision](AppendixJ/AngleCollision.lean), [parametrization](AppendixJ/AngleParameter.lean) | The common root occurs exactly at $s=u^2$ and $ub=-1$. The rational formula for $u$ on $E_3$ loses no finite admissible point. Lean derives the square of the conic on the ordinary part. J.S4 remains partial. |
| J.5.2 and J.6.2, pp. 193–194 and 197 | [Graph](AppendixJ/SectionApproximation.lean), [initial equations](AppendixJ/SectionJets.lean), [Taylor estimates](AppendixJ/SectionTaylor.lean), [cuts](AppendixJ/SectionTranslate.lean) | After cancellation of the linear part, substitution of the graph through order $k$ has error of order at least $k+2$. Polynomial combinations therefore give the local estimates on the full section, even in a nonreduced ring. |
| J.6.5, p. 199 | [Pole test](AppendixJ/SectionPole.lean), [ambient system](AppendixJ/SectionAmbient.lean) | At each possible positive-spectrum pole, membership of the seven pure sixth powers in the ideal of quartic initial forms suffices for a vanishing local layer. The arithmetic is external. |
| J.7, pp. 200–202 | [Transverse variables](AppendixJ/RelativePolynomial.lean), [specialization](AppendixJ/RelativeTransfer.lean) | The moving chart uses the first 214 equations. The angular displacement belongs to the maximal ideal, outside the list generating the normal ideal. Clearing a denominator nonzero at the point preserves the joint error bound. |
| J.S1, pp. 175 and 202, and Theorem 16.1, p. 50 | [SectionTests](AppendixJ/SectionTests.lean), [PaperPolynomial](integration/PaperPolynomial.lean) | Lean constructs all section hypotheses for the finite components from the polynomial data, then invokes the proved implication of stage 23. |

### Remaining polynomial hypotheses

1. Prove [Jet.identities](AppendixJ/JetTangent.lean) in the ordered chamber, including the progression case.
2. Supply the independent quadratic and corrected cubic rows from the first 214 equations on the indicated open chart. The rational functions in their binary restrictions have now been identified in Lean.
3. At the collision supply the restricted quartics and cancellations from the full 700 equations away from the poles. At the two possible poles supply [PoleData](AppendixJ/SectionPole.lean). The direct route requires no separate lift from finite characteristic.
4. Prove the moving and endpoint polynomial memberships, power witnesses, and endpoint elimination. The errors for the quadratics must lie in the maximal ideal times the square of the transverse ideal. Total degree three alone is insufficient.

The [external calculation](tests/check_collision_layers.py) gives a direct check in the coefficient algebras modulo the two quartics on [guide page 53](Progress.pdf#page=53). With $z_4=0$ it finds ranks 204/210, 461/462, and 924/924 in degrees four, five, and six in each case. This concerns multiples of the quartic initial equations. No claim is made about the precise nilpotence exponent of the local section. Table 26 uses a different cut and finite-field specializations. The [audit record](evidence/checks-stage-24.txt) distinguishes the computations from the Lean proofs. Morrey’s principle remains separate.

## Stage 23 · Necessary equations at constant states and cylinders

In the ordered problem on the original paper ideal, [incidence_of_identities](integration/PaperJet.lean) needs just the two Heisenberg determinant identities in addition to the spectrum and component hypotheses. Lean now supplies the bracket chart from G.S1 and derives the equations to be differentiated. Local estimates at cylinders enter only after incidence.

| Printed location | Lean sources | Result |
|---|---|---|
| G.1.1, pp. 113–115 | [JetForcing](AppendixJ/JetForcing.lean), [JetRestore](AppendixJ/JetRestore.lean), [JetResidual](AppendixJ/JetResidual.lean), [JetRows](AppendixJ/JetRows.lean) | Commuting the derivatives of the brackets gives the lower equations. Doing so for the six readings gives 45 residuals. All 56 indexed polynomials vanish in every labeled frame, including after a change of labels. |
| G.S1, p. 116 | [ClassificationTarget](integration/ClassificationTarget.lean), [PaperJet](integration/PaperJet.lean) | The proof of `paper_coverage` uses the existing theorem `exists_bracket_pivot` directly. |
| J.1.9, pp. 181–182 | [JetStill](AppendixJ/JetStill.lean), [JetVariation](AppendixJ/JetVariation.lean), [JetTables](AppendixJ/JetTables.lean), [JetDeterminants](AppendixJ/JetDeterminants.lean), [JetTangent](AppendixJ/JetTangent.lean) | Lean evaluates and linearizes the equations at the joint null states. It proves positivity for the displayed 132 and 15 coefficients and, subject to the determinant identities, bounds the Zariski tangent dimension at each of the four states by three. |
| J.S2, pp. 189–192 | [PaperJet](integration/PaperJet.lean) | With these identities, every minimal component of transcendence degree greater than three has a nonzero cylindrical point. |
| J.2.9, pp. 188–189, and J.S5, pp. 200–202 | [JetTerminal](AppendixJ/JetTerminal.lean), [JetEvolution](AppendixJ/JetEvolution.lean), [JetCylinder](AppendixJ/JetCylinder.lean), [JetRescaling](AppendixJ/JetRescaling.lean), [JetSection](AppendixJ/JetSection.lean) | The six derivatives of the two final readings are recovered. The 52 seed equations, six commutator defects, 156 first derivatives, and 486 further derivatives hold in every frame. Differentiation precedes the cuts. The equations survive localization and passage to a possibly nonreduced section. |
| J.S1, pp. 175 and 202, and Theorem 16.1, p. 50 | [JetComponents](AppendixJ/JetComponents.lean), [JetBound](AppendixJ/JetBound.lean), [PaperJet](integration/PaperJet.lean), [PaperFinite](integration/PaperFinite.lean) | Two conditional proofs reach `Frame.DimensionBound` on the original ideal, uniformly for positive decreasing squared stretches of product one. |

### Exact hypotheses still needed

1. **Heisenberg determinants.** For every 0 < s < 1 < u and either sign of each root, [Jet.identities](AppendixJ/JetTangent.lean) requires the ordinary identity off su = 1 and the progression identity on it. The ordinary determinant retains a root factor. The [external cross-check](tests/check_jet_replay.py) matches all 56 × 17 entries after the column change and verifies both complete formulas in exact arithmetic. These equalities remain premises in Lean.
2. **Cylinder sections.** [ordered_dimension_of_identities](integration/PaperJet.lean) uses `PaperCylinderTests` in the presentations of each potentially oversized component of the original ideal. The [ChartRows](AppendixJ/ChartRows.lean) inputs include the fixed-angle and moving-angle calculations, endpoint equations, joint error bounds, collision tests, and lifts to characteristic zero at the exceptional poles.
3. **Alternative domain for the same local work.** [ordered_dimension_from_finite](integration/PaperFinite.lean) instead uses [finiteTests](AppendixJ/JetComponents.lean). For every normalized positive simple spectrum (s, 1, u), in any order, it suffices to give the local data for minimal components of the 700-equation system of transcendence degree greater than three that meet a chart point with a² ≠ 11. The finite ideal lies in the ideal of frame relations. A containing component can therefore be larger. This is a sufficient condition and may be stronger than working on the original component.

Morrey’s analytic interior principle remains separate in the final classification. The [audit record](evidence/checks-stage-23.txt) covers the standalone project and 30 integration modules using 541 main prerequisites. The four declarations in [ClassificationAssembly](integration/ClassificationAssembly.lean) retain their earlier evidence.

## Stage 22 · From the geometric equations to the classification ring

For the actual compatibility ideal, [ordered_dimension_from_rows](integration/PaperRows.lean) gives the original ordered statement of Theorem 16.1 under G.S1 and the tests detailed below. No separate choice of an invariant family, rank data, or first-derivative formulas occurs among its hypotheses. The [reading guide](Progress.pdf#page=43) explains the argument in four pages.

| Printed location | Lean sources | Result |
|---|---|---|
| G.1.1, pp. 113–115 | [CoframeData](AppendixJ/CoframeData.lean), [direction 0](AppendixJ/CoframeSolve0.lean), [direction 1](AppendixJ/CoframeSolve1.lean), [direction 2](AppendixJ/CoframeSolve2.lean), [CoframeReconstruction](AppendixJ/CoframeReconstruction.lean) | The coframe and six readings determine the 27 bracket derivatives over the complex numbers. Only nonzero squared stretches and their pairwise differences are used as spectral divisors. |
| G.1.2, p. 115, and J.1.3, p. 177 | [DifferentiatedSeeds](AppendixJ/DifferentiatedSeeds.lean), [RealProlongation](AppendixJ/RealProlongation.lean), [PaperSeeds](integration/PaperSeeds.lean) | Extending coefficients commutes with every word. The three lower equations, 45 third-order residuals, and commutator defects with all their derivatives give precisely the paper ideal after taking the radical. |
| J.1.3, p. 177 | [InvariantPrimes](AppendixJ/InvariantPrimes.lean), [InvariantQuotient](AppendixJ/InvariantQuotient.lean), [MinimalPuncture](AppendixJ/MinimalPuncture.lean) | Derivations pass to the radical and each minimal prime. A maximal invariant ideal subject to meeting the puncture is prime. This algebraic argument allows nonreduced rank loci. |
| J.1.2–3, pp. 176–177 | [StateDerivations](AppendixJ/StateDerivations.lean), [ConeCommutators](AppendixJ/ConeCommutators.lean), [PunctureRanks](AppendixJ/PunctureRanks.lean), [PunctureJacobian](AppendixJ/PunctureJacobian.lean), [PunctureSpans](AppendixJ/PunctureSpans.lean) | The Euler field separates weights. The Jacobian, spatial, and augmented ranks are constant on the puncture since the ideals of minors are preserved. |
| J.1.3, p. 177, J.1.7, p. 179, and J.2.2, p. 183 | [InvariantData](AppendixJ/InvariantData.lean), [MinimalOrbit](AppendixJ/MinimalOrbit.lean) | Each positive-dimensional component admits a minimal weighted ray of Heisenberg or cylinder type. The selected cone has coordinate ring ℂ[t]. This makes no uniqueness claim about the choice of family. |
| J.1.9, pp. 181–182 | [PunctureCharacters](AppendixJ/PunctureCharacters.lean), [CircuitFromCoframe](AppendixJ/CircuitFromCoframe.lean) | Agreement on the puncture implies equality in the prime quotient. This identifies the frame used for every subsequent label change. |
| J.S2, pp. 189–192, and J.S1, pp. 175 and 202 | [ConeFromCoframe](AppendixJ/ConeFromCoframe.lean), [PaperRows](integration/PaperRows.lean) | On the actual quotient, the ordered minor suffices for incidence given the bracket input. The local tests then give the dimension bound. |

### Hypotheses at the end of this stage

1. **Bracket coverage.** The focused build accepts the conclusion of [exists_bracket_pivot](integration/ClassificationTarget.lean). This is the previously proved G.S1 result on the original paper ideal. Its full proof is outside the 38-module dependency set. The final application of that existing theorem to the new implication remains to be compiled in the combined project.
2. **Heisenberg states.** [OrderedMinor](AppendixJ/OrderedMinor.lean) needs necessary rows in the indicated generating frames and the nonzero minor at a chosen null pair in the ascending order. The geometric progression uses its own minor. The coefficient factorizations remain external. No local cylinder estimate enters [paper_row_incidence](integration/PaperRows.lean).
3. **Cylinder tests.** [LabelFrame.localRows](AppendixJ/ChartSpectrum.lean) requests [ChartRows](AppendixJ/ChartRows.lean) in the six presentations. This includes the fixed-angle identities, the moving-angle and endpoint equations, the error bounds, the collision tests, and the characteristic-zero lifts at the exceptional poles. The exact domains are unchanged from stage 21.

The uniform conclusion assumes positive decreasing squared stretches with product one. The classification still uses Morrey’s analytic interior principle. The ordinary stage build is independent of the main project. The [focused check](README.md#check-the-connection-to-the-classification) compiles the two new integration files with three existing coframe modules. The [audit record](evidence/checks-stage-22.txt) separates the new checks from those carried forward.

## Stage 21 · From the ordered test to the full quotient

The standalone theorem [cone_dimension_from_rows](AppendixJ/ConeFromRows.lean) proves the bound in J.S1 for a quotient of the seventeen-variable complex polynomial ring subject to the data below. The input is required only at minimal primes of transcendence degree greater than three. The theorem deduces cylinder incidence, reaches a finite chart, finds a point missing from the component, and applies the local bound. [Guide pages 39–42](Progress.pdf#page=39) follow these steps.

### Follow the proof

| Printed location | Lean files | What Lean checks |
|---|---|---|
| G.1.1, p. 113, and J.1.9, pp. 181–182 | [LabelJet](AppendixJ/LabelJet.lean), [LabelFrame](AppendixJ/LabelFrame.lean), [ReverseJet0](AppendixJ/ReverseJet0.lean), [ReverseJet1](AppendixJ/ReverseJet1.lean), [ReverseJet2](AppendixJ/ReverseJet2.lean), [PlanarJet0](AppendixJ/PlanarJet0.lean), [PlanarJet1](AppendixJ/PlanarJet1.lean), [PlanarJet2](AppendixJ/PlanarJet2.lean), [LabelChange](AppendixJ/LabelChange.lean) | Write the first derivative as a sparse quadratic plus the six free columns. Check each of 27 identities and the bracket law under each generating transposition. |
| G.1.1, pp. 113–115, J.1.9, pp. 181–182, and J.2.1, p. 182 | [LabelSymbol](AppendixJ/LabelSymbol.lean), [LabelRegular](AppendixJ/LabelRegular.lean), [SecondReadings](AppendixJ/SecondReadings.lean), [LabelGeneration](AppendixJ/LabelGeneration.lean) | Work modulo the vector space of generated readings. The commutators and the two selected second derivatives force all 18 residual derivatives to vanish. Involutivity gives equality of the two generated subalgebras. Each surjective reading map presents the same algebra modulo its own kernel. |
| J.1.3–4, p. 177, and J.S2, p. 189 | [LabelOrbit](AppendixJ/LabelOrbit.lean), [ComponentLabels](AppendixJ/ComponentLabels.lean) | Identify the original seventeen readings given the sparse first expansion and eight pivots. Restrict the transformed readings to an entire weighted ray with its three spatial rates. |
| J.1.8–9, pp. 180–182 | [LabelSigns](AppendixJ/LabelSigns.lean), [SignJet0](AppendixJ/SignJet0.lean), [SignJet1](AppendixJ/SignJet1.lean), [SignJet2](AppendixJ/SignJet2.lean), [SignedFrame](AppendixJ/SignedFrame.lean), [RootChoice](AppendixJ/RootChoice.lean), [CenterReversal](AppendixJ/CenterReversal.lean), [OrderedMinor](AppendixJ/OrderedMinor.lean) | Reverse the order of the ruler and prescribe the two signs independently. A single pair of roots suffices for both branches of the determinant test. Lean also gives the implication from the two factor identities and the 132 and 15 positive coefficient entries. |
| J.2.1, p. 182, J.3.6, p. 192, and J.7.3–4, pp. 201–202 | [CylinderLabels](AppendixJ/CylinderLabels.lean), [MixingChart](AppendixJ/MixingChart.lean), [ChartSpectrum](AppendixJ/ChartSpectrum.lean) | Take each cylinder to the third axis. If necessary, exchange the planar entries to reach a finite coordinate with square different from 11. Normalize the positive simple ruler in the resulting presentation. |
| J.S3 and J.5.2–4, pp. 193–195 | [OrdinaryPlane](AppendixJ/OrdinaryPlane.lean), [IndependentCut](AppendixJ/IndependentCut.lean) | On the independent three-cut section, five square reductions leave the tilt plane. The conic and corrected cubic isolate zero at a good angle. The error estimates and height bound exclude this point from any oversized component. One such point on each line suffices here. The full count of exceptional angles is not a consequence of this step. |
| J.6.5, p. 199, and J.S5, pp. 200–202 | [ChartRows](AppendixJ/ChartRows.lean) | Combine the missing point with the ordinary, signed, collision, and endpoint tests. Row hypotheses occur only on the indicated domains. The proof does not assume a local dimension bound or a separate isomorphism at infinity. |
| J.S2, p. 189, and J.S1, pp. 175 and 202 | [LabelIncidence](AppendixJ/LabelIncidence.lean), [MinimalComponents](AppendixJ/MinimalComponents.lean), [ConeFromRows](AppendixJ/ConeFromRows.lean) | Use the ordered test to force incidence. Apply the finite chart proof to the component. Every independent family on the full quotient stays independent on some minimal component, even for a nonradical defining ideal. |

### Exact hypotheses and remaining work

Fix the decreasing normalized positive simple ruler (s, 1, u) with s > 1 > u > 0. For each putative oversized minimal prime I, supply the following fields of **ComponentRows**.

1. **Family and circuit.** Supply the component fields, selected prime family Z with I contained in Z, coframe away from the vertex, and a nonzero point. The family and derivation assumptions are detailed under Stage 20. CircuitReadings specifies the first expansion, six selected first derivatives, and two selected second derivatives on the original component. LabelJet uses the expressions in the main project's [quadratic expansion](../lean/Ericksen/FrameQuadraticExpansion.lean) and [coefficient table](../lean/Ericksen/FrameCoefficients.lean). The link to the original circuit must still be instantiated in Lean.
2. **OrderedMinor.** Supply a joint null pair, the array of 56 equations, and the appropriate nonvanishing minor at that pair in the ascending order (u, 1, s). Show the selected rows belong to the relation ideals for all generating frames with that ruler. The two arithmetic factorizations are an alternative route to nonvanishing via ordered_minor_from_tables. The standalone result constructs the label changes and the sign choices.
3. **LabelFrame.localRows.** Supply ChartRows in the six indicated presentations for their normalized ratios. IndependentData needs the specialized nonzero pivot, numerator, and denominator polynomials, their obstruction identity, and the three-cut rows where defined. The section requires a unit pivot matrix, square identities, two leading forms, and local error bounds. UnmixedRows and MixingRows require the endpoint elimination and the applicable local tests, including the collision quartics where defined and a lifted layer at each applicable positive pole. The pole conditions are 9 − 26u + 9u² = 0 or 1 − 6u + u² = 0 at the collision in the chosen chart.

These are explicit hypotheses for the compatibility ideal. The [original-ring adapter](integration/ResidueReduction.lean) retains its earlier inputs. No new certificate was added. The arithmetic replay and the characteristic-zero interpretation of its exceptional witnesses remain distinct tasks.

The [audit](evidence/checks-stage-21.txt) covers all 329 standalone mathematics modules. The [new tests](tests/Labels.lean) exercise reversal, the endpoint at infinity, the reciprocal change, the ordinary tilt calculation, and the generated algebra. Ten targeted axiom reports accompany the full transitive audit. The main and integration sources are unchanged.

## Stage 20 · Why the moving family must be a curve

The dimension conclusion of J.2.6 now follows directly from the two spatial generators and the scale flag. A count of weighted sections replaces the degree-two intersection calculation in the formal argument. The paper's Whitney identities and individual intersection signs in (R6) remain outside the scope of the audit. [Guide pages 35–38](Progress.pdf#page=35) give the proof.

### Follow the proof

| Printed passage | Lean sources | Result |
|---|---|---|
| J.2.6, pp. 185–186 | [GridMinimum](AppendixJ/GridMinimum.lean), [GridBarrier](AppendixJ/GridBarrier.lean), [GridGrowth](AppendixJ/GridGrowth.lean) | On a finite rectangle the forward diagonal and two backward neighbors give a minimum principle. A cubic comparison polynomial converts a uniform quadratic lower bound into arbitrarily large values at (1,1). |
| J.1.2, p. 176, and J.2.6 | [TwistLift](AppendixJ/TwistLift.lean), [TwistDenominator](AppendixJ/TwistDenominator.lean), [TwistCutoff](AppendixJ/TwistCutoff.lean) | Clear all entries of each local solution. The Nullstellensatz at the vertex and homogeneous components give simultaneous lifts for every sufficiently large scale degree. |
| J.2.6 | [SectionSquare](AppendixJ/SectionSquare.lean), [TwistGrowth](AppendixJ/TwistGrowth.lean) | Two independent ratios from the bracket projection supply a square of independent monomials in every motion degree. |
| J.1.10–11, p. 182, and J.2.6 | [ThreeQuotients](AppendixJ/ThreeQuotients.lean), [FlagSystems](AppendixJ/FlagSystems.lean), [FlagGrid](AppendixJ/FlagGrid.lean) | Pair triples with the kernel generator, the Euler lift on the kernel, and a motion vector on the common kernel. The three image dimensions give the inequality for the count. |
| J.2.6 | [MotionCofactor](AppendixJ/MotionCofactor.lean), [TwistAtFrame](AppendixJ/TwistAtFrame.lean), [FlagCurve](AppendixJ/FlagCurve.lean) | The local frame determinant is a unit. It supplies the first lifts, and the vertical row supplies the second. The count forces dimension one. In higher dimensions the premise of the old intersection implication is impossible. |
| J.1.2–4, pp. 176–177, and J.3.2–5, pp. 189–191 | [CurveChartBound](AppendixJ/CurveChartBound.lean), [SliceLaws](AppendixJ/SliceLaws.lean), [GradedTransport](AppendixJ/GradedTransport.lean), [ConeLaws](AppendixJ/ConeLaws.lean) | Obtain the curve chart bound from transcendence degree, prove the change of tangent frame by rescaling, and construct the normalized field, frames, trace, and curve data on a graded prime family. |
| J.1.7–8, pp. 179–181, J.2, pp. 182–188, and J.S2, p. 189 | [PolynomialFamily](AppendixJ/PolynomialFamily.lean), [StateAlternative](AppendixJ/StateAlternative.lean) | The moving case contradicts the common-center obstruction. Throughout the puncture the readings are either Heisenberg states with zero spatial columns or cylinders with the prescribed rates. |
| J.1.3–4, p. 177, and J.S2 | [OrbitPolynomial](AppendixJ/OrbitPolynomial.lean), [OrbitAction](AppendixJ/OrbitAction.lean), [MinimalRay](AppendixJ/MinimalRay.lean), [RayRing](AppendixJ/RayRing.lean) | Under minimality, the orbit kernel is the ideal of the family. A normalized bracket maps to the scale parameter, so the coordinate ring of the entire selected cone is ℂ[t]. |
| J.S2 and J.S1, pp. 189 and 175 | [FamilyIncidence](AppendixJ/FamilyIncidence.lean) | On an oversized component with the center pivots, every nonvertex point of the family is cylindrical. The bound of three follows if the local bounds are supplied on each finite chart and at infinity. |

### Exact hypotheses

Take the polynomial ring in the seventeen readings. Write I for the component ideal and Z for the chosen family ideal, with I contained in Z.

* **Family geometry.** Give a graded prime Z with a nonzero point, a bracket cover away from the vertex, and generators with fixed Jacobian rank off the vertex. The spatial columns and Euler must be tangent to the generators. Supply the column weights and constancy of the spatial and augmented ranks. These are the fields of PolynomialFamily, with primality and the point passed separately.
* **The dichotomy.** Supply the component derivations and their actions, homogeneity and bracket identities (ComponentFields), a simple ruler, and SpatialCoframe on the punctured family. PolynomialFamily.alternatives takes no center test, ambient dimension bound, or assumption of minimality beyond the specified family data.
* **A single ray.** Add ComponentFields.minimalOn, maximality of the family ideal among invariant primes on the component retaining a bracket. Then unique_projective and minimal_ring apply to either branch. The latter identifies the ring including the vertex. Its transcendence degree is one. This is a statement about Z.
* **Incidence.** For cylinder_incidence take I prime and stable under nonzero weighted scaling, real simple ratios, transcendence degree above three on I, and CenterPivot for I. The two published tests suffice via center_pivot_of_tests. The proof needs no extra maximality assumption. The theorem chart_incidence places a normalized point on I.
* **Dimension.** The theorem dimension_from_charts still takes the bound on the component at incident finite parameters and at infinity, for each of the three labels. A small minimal cone alone does not give a bound on I.

The [optional adapter](integration/ResidueReduction.lean) carries its earlier signature. SliceFrames.higher_laws supplies the corresponding trace and rank-two implication under the standalone slice hypotheses. Instantiation for the original ring remains to be checked in the combined project. The [audit](evidence/checks-stage-20.txt) covers 297 mathematics modules. The [examples](tests/Family.lean) exercise quadratic and linear counts and all three orbit weights. Ten named axiom checks supplement the full ledger traversal. Main and adapter counts carry forward.

## Stage 19 · Trace through ramification and the spatial ranks

[SliceFrames.scale_trace_all](AppendixJ/ScaleTraceAll.lean) constructs the scale trace in every dimension. Stage 18 identified possible poles of the trace on top forms. The new argument treats every prime of every chart and proves all those local tests. The [guide](Progress.pdf#page=31) explains the proof on pages 31–34. This is an algebraic proof of the obstruction used in J.1.4. The paper gives the curvature argument.

### Follow the proof

| Printed passage | Lean sources | Result |
|---|---|---|
| J.1.4, p. 177 | [PrimePivot](AppendixJ/PrimePivot.lean), [BranchParameter](AppendixJ/BranchParameter.lean), [ResidueRelation](AppendixJ/ResidueRelation.lean) | Localize the factorial target at a prime f. At each branch of the integral closure, choose a parameter t, write bf = atᵉ with local units a and b, and obtain a simple residue relation for every integral element. |
| J.1.4, p. 177 | [BranchDifferentials](AppendixJ/BranchDifferentials.lean), [OneBranchRow](AppendixJ/OneBranchRow.lean), [LogBranchRow](AppendixJ/LogBranchRow.lean) | After a common factor outside the branch prime is cleared, the target rows and dt suffice for all integral differentials. Differentiating the parameter equation puts f dt in the prime times the target span locally. |
| J.1.4, p. 177 | [PrimeDeterminant](AppendixJ/PrimeDeterminant.lean), [BranchDeterminant](AppendixJ/BranchDeterminant.lean), [BranchBound](AppendixJ/BranchBound.lean) | Two copies of dt in a determinant give zero. For the relative wedge coefficient z, the product fz vanishes at every branch above f, even after multiplication by an integral element. |
| J.1.4, p. 177 | [TraceSpecialization](AppendixJ/TraceSpecialization.lean), [TraceContraction](AppendixJ/TraceContraction.lean), [IntegralRows](AppendixJ/IntegralRows.lean), [IntegralVolume](AppendixJ/IntegralVolume.lean) | Each embedding pulls a common prime in the algebraic closure back to a branch. Summing and contracting detects divisibility on the target. |
| J.1.4, p. 177 | [PrimeCancellation](AppendixJ/PrimeCancellation.lean), [WedgeRegularity](AppendixJ/WedgeRegularity.lean) | Repeated cancellation proves that Tr(hz) belongs to the base ring for every integral multiplier h. This uses a factorial base with all positive integers invertible, a finite separable extension, and independent target rows spanning base differentials. |
| J.1.2–4, pp. 176–177 | [PivotOrientation](AppendixJ/PivotOrientation.lean), [PivotDifferentials](AppendixJ/PivotDifferentials.lean), [PivotSpan](AppendixJ/PivotSpan.lean), [WedgeDuality](AppendixJ/WedgeDuality.lean) | Track the reciprocal row and its sign in every pivot, verify the target span, and prove trace duality for integral coordinate wedges. |
| J.1.4 and J.1.10–11, pp. 177 and 182 | [ScaleTraceAll](AppendixJ/ScaleTraceAll.lean), [FamilyRank](AppendixJ/FamilyRank.lean) | Every trace test passes. A point uses the empty determinant. At positive spatial rank the Euler lift exists and the rank is at most two. Spatial rank two gives a single projected motion and the flag. |
| J.2.6, pp. 185–186, and J.S2, pp. 189–192 | [IntersectionReduction](AppendixJ/IntersectionReduction.lean), [TraceIncidence](AppendixJ/TraceIncidence.lean) | Under the remaining hypotheses below, a nonzero cylinder state lies on the selected family and on its component. |

### Exact hypotheses

The trace uses a selected prime family with its generic slice, global units, frames, coordinate fraction generation, prescribed action of the dual derivations, and cover off the vertex. The closed-state result adds fixed ranks and a nonvertex state of positive spatial rank. The rank calculation alone does not exclude rank zero.

`SliceFrames.cylinder_from_intersection` assumes the simple spectrum, oversized prime component, stability, compatible spatial and Euler derivations, coframe, fixed ranks, chart dimensions, and constancy of global regular functions. It takes the center tests at the Heisenberg states. It asks for [IntersectionInput](AppendixJ/FlagDimension.lean) only at spatial rank two in projective dimension at least two. This includes first Chern class data, the two second-degree Whitney formulas, and the degree map with its three signs. The theorem takes no trace, residue, projection, ramification, or cylinder-incidence assumption.

The [integration adapter](integration/ResidueReduction.lean) retains its Stage 16 signature. Its higher-dimensional premise explicitly includes the scale trace. `SliceFrames.higher_trace_and_intersection` supplies the trace conjunct from the stated slice hypotheses alongside the intersection input. Connecting this result in the adapter is deferred to integration. J.S1 and the bound in Theorem 16.1 remain conditional. The tangent identities and their transport, the local cylinder equations, changes of labels, and lifts from good reduction still require work.

### Verification scope

The [standalone audit](evidence/checks-stage-19.txt) covers 272 modules, including 23 new ones. [Four examples](tests/Ramification.lean) check a quadratic trace given the degree and involution, a seventh-power branch with varying units, a noninitial pivot in dimension four, and a repeated denominator factor. The [previous check](evidence/checks-stage-18.txt) is archived. Main and integration sources and the computational certificates are unchanged. The [Stage 16 record](evidence/checks-stage-16.txt) gives the previous integration check.

## Stage 18 · The finite projection and the trace dual

[SliceFrames.trace_reduction](AppendixJ/ProjectionReduction.lean) constructs a projection and a pair of finite lists of local trace conditions in positive projective dimension. The selected prime cone, its generic slice, generation by fractions, the punctured cover, the slice frames with their global unit hypothesis, and dual derivations are the geometric setting. The construction needs no projection, regularity assumption, or external computation as input.

### Follow the proof

| Printed passage | Lean sources | Result |
|---|---|---|
| J.1.2–3, pp. 176–177 | [ProjectionCenter](AppendixJ/ProjectionCenter.lean), [ProjectionGrades](AppendixJ/ProjectionGrades.lean), [ProjectionFinite](AppendixJ/ProjectionFinite.lean) | Successive linear projections of the bracket coordinates preserve their common zero set. A weighted degree cutoff gives finite generation over the section algebra. |
| J.1.2–4, pp. 176–177 | [ProjectionCharts](AppendixJ/ProjectionCharts.lean), [ProjectionBasis](AppendixJ/ProjectionBasis.lean) | `finite_bracket_projection` proves module finiteness on the cone and each normalized chart. The m ratios over a first section form a transcendence basis. This supplies Stage 17's `BracketProjection`. |
| J.1.4, p. 177 | [OverlapVolumes](AppendixJ/OverlapVolumes.lean), [VolumeDivision](AppendixJ/VolumeDivision.lean), [TwoChartTrace](AppendixJ/TwoChartTrace.lean) | Local frames and the Nullstellensatz clear an extending form using a product that excludes the omitted section. Two distinct pivots suffice since at least one differs from any given omitted index. There is no assertion that two opens cover projective space. |
| J.1.4, p. 177 | [OrderedWedges](AppendixJ/OrderedWedges.lean), [VolumeSamples](AppendixJ/VolumeSamples.lean), [ChartTraceTests](AppendixJ/ChartTraceTests.lean) | Strictly increasing subsets of the seventeen coordinates and a finite set of bounded-weight monomials suffice to test the whole polynomial wedge module. |
| J.1.4, p. 177 | [ChartParameters](AppendixJ/ChartParameters.lean), [ChartScalarTrace](AppendixJ/ChartScalarTrace.lean), [DualVolumes](AppendixJ/DualVolumes.lean) | The target is an integrally closed polynomial ring in every pivot. A regular scalar has polynomial field trace. Regularity for all multiples of a wedge is equivalent to trace-dual membership of its coefficient relative to the affine volume. |
| J.1.4, p. 177 | [TargetDenominators](AppendixJ/TargetDenominators.lean), [PrimeDenominators](AppendixJ/PrimeDenominators.lean), [LocalTraceDual](AppendixJ/LocalTraceDual.lean), [PoleTests](AppendixJ/PoleTests.lean) | One polynomial downstairs clears the wedge coefficient upstairs. Its prime factors suffice for every scalar pairing. Local regularity at these primes implies polynomiality, including for repeated factors. |
| J.1.10–11, p. 182, and J.S2, pp. 189–192 | [ProjectionReduction](AppendixJ/ProjectionReduction.lean) | Passing the tests on the two charts yields the scale trace and top obstruction. In dimension at least two, `TraceReduction.invariants` then supplies the projective invariants with the separate intersection input at spatial rank two. |

### Exact boundary of the result

Let A be the target polynomial chart ring and B the normalized source ring. For a coordinate wedge with coefficient z in the pulled-back affine volume, choose nonzero d in A with dz in B. For each sampled b and each selected prime f dividing d, prove that some a in A with f not dividing a makes a Tr(bz) polynomial. The scalar theorem settles all pairings when z is regular, and all primes away from d in general. A pole of z can cancel under trace. The needed conclusion concerns Tr(bz).

`PolePlan.iff_duality` is an equivalence on one chart. Passing the two plans is **sufficient** for the higher-dimensional scale trace. The construction uses classical choices for a fixed family. It supplies neither a computed list for the full spectrum nor a proof that the local tests always pass. These are geometric obligations. No new computational certificate is requested. The intersection laws, constant-state tangent tests, and cylinder inputs remain separate. The dimension theorem remains conditional.

### Verification scope

The [audit](evidence/checks-stage-18.txt) covers all 249 standalone modules, 28 of them new. [ProjectionMap](tests/ProjectionMap.lean) exercises the projection conclusion, repeated wedge rows, the divisor at infinity, the pivot ratio, and cancellation at a repeated prime. The [guide](Progress.pdf#page=27) works through the argument on pages 27–30. Main and integration sources are unchanged. The [Stage 16 record](evidence/checks-stage-16.txt) contains the preceding integration check.

## Stage 17 · The scale trace in higher dimension

On the selected normalized family, [SliceFrames.bracket_trace](AppendixJ/BracketTrace.lean) constructs a single trace. It takes the weighted cone cover and the dual slice derivations already used by the project, a choice of weight-one projection data, and regularity of the pushforward of top forms. The trace works for every allowed family of local corrections. No computational certificate enters its construction.

### Follow the proof

| Printed passage | Sources | What Lean proves |
|---|---|---|
| J.1.2–3, pp. 176–177 | [BracketOpen](AppendixJ/BracketOpen.lean), [BracketPoints](AppendixJ/BracketPoints.lean), and [BracketLocality](AppendixJ/BracketLocality.lean) | Normalize by a nonzero weight-one section. Every maximal ideal comes from a projective reading. Rescaling preserves evaluation. Local fractions admit chart denominators. |
| J.1.3–4, p. 177 | [SliceCotangent](AppendixJ/SliceCotangent.lean), [ScaleDifferentials](AppendixJ/ScaleDifferentials.lean), [ScalarCharts](AppendixJ/ScalarCharts.lean), and [ScaleCharts](AppendixJ/ScaleCharts.lean) | The rows of the cotangent frame are differentials of local coordinates. Local derivations preserve regular functions. Scalar localization gives denominator clearing for differential rows. |
| J.1.4, p. 177 | [ScaleFaces](AppendixJ/ScaleFaces.lean), [VertexAverage](AppendixJ/VertexAverage.lean), and [VertexOmission](AppendixJ/VertexOmission.lean) | Every mixed boundary is in the complex span of anchored determinants. A selected endpoint serves as anchor, leaving at least one vertex unused. Summing out that vertex avoids imposing regularity on its weights. |
| J.1.4, p. 177 | [ChartDenominators](AppendixJ/ChartDenominators.lean), [ChartWeights](AppendixJ/ChartWeights.lean), [ChartFaces](AppendixJ/ChartFaces.lean), [ChartVolume](AppendixJ/ChartVolume.lean), and [ChartSampling](AppendixJ/ChartSampling.lean) | For each proposed finite relation, construct one partition per chart. The powers account for repeated vertices. The two sampling identities reduce the whole family of boundary rules to nonvanishing modulo extending forms. |
| J.1.2 and J.1.4, pp. 176–177 | [ProjectionDirections](AppendixJ/ProjectionDirections.lean), [ChartOrientation](AppendixJ/ChartOrientation.lean), [LaurentCharts](AppendixJ/LaurentCharts.lean), [LaurentSeparation](AppendixJ/LaurentSeparation.lean), and [ProjectionTrace](AppendixJ/ProjectionTrace.lean) | Separability forces the logarithmic Jacobian to be invertible. Consecutive differences give sign (−1)ᵐ. The trace of the pullback has magnitude equal to the extension degree. Regular affine volumes have zero constant coefficient, including at infinity. |
| J.1.10–11, p. 182, and J.S2, pp. 189–192 | [BracketTrace](AppendixJ/BracketTrace.lean) | The constructed trace supplies the top obstruction. Under the scale rank hypotheses, positive spatial rank gives two independent directions and rank at most two. In projective dimension at least two the projective invariant package still calls the intersection argument at spatial rank two. |

### The two trace inputs at Stage 17

1. **Projection.** Construct `BracketProjection` on the selected family. The ratios of the m+1 weight-one sections must be algebraically independent, generate the chosen intermediate field over ℂ, and give a finite extension to the rational function field. These are rational data. For the next step one also needs geometric control of the projection on the opens.
2. **Regularity.** Prove `SliceFrames.regularTrace` for that same choice. For every omitted index q, divide a top form extending across q by the pullback of logarithmic volume and apply the field trace. The result must lie in the complex span of ordinary affine volume coefficients on the corresponding open, expressed relative to logarithmic volume. This is the comparison at the branch locus. Computing the trace on a pullback settles only its normalization.

The scale trace is already constructed for points and curves without these hypotheses. The new criterion supplies the trace required by [HigherLaws](integration/ResidueReduction.lean) once the two inputs are established. The standalone result leaves that adapter unchanged. The rank-two Whitney identities and intersection signs in J.2.6, the center tangent tests, and the cylinder estimates on both mixing charts remain separate. The dimension theorem is conditional.

### Verification scope

The [build record](evidence/checks-stage-17.txt) covers 221 standalone modules, including 21 new ones. The [projection tests](tests/Projection.lean) include a simple pole which restores a constant term. The integration sources and main project are unchanged. Their previous checks are recorded in [stage 16](evidence/checks-stage-16.txt) and the main project evidence.

## Stage 16 · Global residues and the scale trace on a curve

The [classification connection](integration/ResidueReduction.lean) now has two incidence statements. For a spectrum and a prime component of dimension greater than three, fix a punctured minimal family and supply the center tests. If the selected cone has dimension at most two, `paper_family_cylinder_small` yields a nonvertex cylinder on both the family and the component. It needs no additional geometric laws. For an arbitrary selected family, `paper_family_cylinder_higher` uses `HigherFamilyLaws` only in projective dimension at least two. Neither incidence theorem uses the local upper bounds on the cylinder lines.

### Follow the proof

| Printed passage | Sources | What is proved |
|---|---|---|
| J.3.2–3, pp. 189–190 | [PoleReduction](AppendixJ/PoleReduction.lean), [LocalResidue](AppendixJ/LocalResidue.lean), and [ChartResidue](AppendixJ/ChartResidue.lean) | Split a form into exact, logarithmic, and regular terms. The logarithmic coefficient is unique. The chain rule transfers the construction to the common derivative at every projective reading. |
| J.1.3 and J.3.2, pp. 177 and 189 | [FinitePoles](AppendixJ/FinitePoles.lean), [CommonPivot](AppendixJ/CommonPivot.lean), and [CurveApproximation](AppendixJ/CurveApproximation.lean) | Denominators have finitely many zeros on a curve chart. Distinct readings can be separated and arbitrary principal parts can be prescribed at finitely many points. |
| J.3.2–3, pp. 189–190 | [PoleSpace](AppendixJ/PoleSpace.lean), [PoleClearing](AppendixJ/PoleClearing.lean), [UniformPoleBound](AppendixJ/UniformPoleBound.lean), and [PoleCover](AppendixJ/PoleCover.lean) | A common polar function controls the auxiliary poles. Finite rank gives a single bound for one step, and induction preserves it. Global constancy makes the intersection with the regular subspace finite-dimensional. |
| J.3.2–3, pp. 189–190 | [SimplePoleTrace](AppendixJ/SimplePoleTrace.lean), [TraceDifferential](AppendixJ/TraceDifferential.lean), [TraceCancellation](AppendixJ/TraceCancellation.lean), and [GlobalCancellation](AppendixJ/GlobalCancellation.lean) | Compressed multiplications have a finite-rank commutator. Its local trace is the residue of the differential. Correcting the operators by finite-rank maps reduces the sum to a trace on a finite-dimensional invariant subspace. |
| J.3.2–3, pp. 189–190 | [ResidueTheorem](AppendixJ/ResidueTheorem.lean) and [ProjectiveResidues](AppendixJ/ProjectiveResidues.lean) | `chartResidue_sum` proves finite support and zero total on the selected projective curve, using the field, chart dimensions, and global constancy proved earlier. `projectiveResidues` supplies the four local and global rules, so the principal-degree theorem applies. |
| J.1.4 and J.3.3, pp. 177 and 190 | [ScaleSectionDegree](AppendixJ/ScaleSectionDegree.lean), [CurveCochain](AppendixJ/CurveCochain.lean), [CurveScaleTrace](AppendixJ/CurveScaleTrace.lean), and [LowDimensionTrace](AppendixJ/LowDimensionTrace.lean) | The scale section must vanish somewhere. Pairing changes of frame with residues gives the positive integer degree and kills all regular corrections. In dimension zero, evaluation on the empty determinant suffices. |
| J.S2, pp. 189–192, and J.S1, pp. 175 and 202 | [ResidueReduction](integration/ResidueReduction.lean) | `paper_dimension_residues` and `ordered_dimension_residues` reach the original algebraic dimension statement subject to `ResidueInputs`. The letter in this name marks the stage at which the residue assumptions were discharged. |

### Remaining hypotheses

* **Higher-dimensional geometry.** For projective dimension at least two, establish the nonzero trace and boundary rule. At spatial rank two in these dimensions the Whitney identities and intersection signs are also required. The proof for a curve does not show that every minimal family is a point or a curve.
* **Constant states.** Supply the tangent tests at the normalized centers, including the arithmetic and transfer between labelings.
* **Cylinder lines.** Supply the local bounds in both mixing charts, with the requisite normal-section calculations, label changes, and lifts from good reduction. The dimension theorem remains conditional. The external witnesses have not been formalized.

### Verification scope

The [record](evidence/checks-stage-16.txt) covers all 200 standalone modules and the 26 modules of the integration check through `ResidueReduction`. The audits reach 840 and 145 theorems, respectively. The four earlier [classification implications](integration/ClassificationAssembly.lean) are included in the total but were not rechecked. The only part of the main project compiled here was the 541-module dependency set. The [residue tests](tests/Residues.lean) exercise the coefficient of a sum with an exact term and a higher pole, and prove that a nonzero residue forces a second nonzero residue at a different reading.

## Stage 15 · From the normalized charts to orders of vanishing

[paper_dimension_projective](integration/ProjectiveReduction.lean) proves the dimension implication on the classification ring under a simple spectrum and `ProjectiveInputs d`. The deduction of J.S1 is conditional. For cylinder incidence, `paper_family_cylinder_projective` uses only the oversized component, the selected family, the center tests, and the remaining geometric laws. It needs no upper bounds on the cylinder lines.

### Reading the new proofs

| Passage | Proof | Scope |
|---|---|---|
| J.1.2–4, pp. 176–177 | [HomogeneousDenominators](AppendixJ/HomogeneousDenominators.lean), [DenominatorIdeal](AppendixJ/DenominatorIdeal.lean), and [GlobalRegularity](AppendixJ/GlobalRegularity.lean) | Homogenize the local fractions. A high weighted piece containing one is stable under multiplication by a globally regular element. Algebraic closure forces the element to be constant. The actual family supplies the cover and grading in `family_regular_constant`. |
| J.1.3, p. 177 | [RationalDerivative](AppendixJ/RationalDerivative.lean), [ReadingField](AppendixJ/ReadingField.lean), and [SliceDirections](AppendixJ/SliceDirections.lean) | A tangent vector gives a well-defined derivation on the entire normalized function field. The homogenization argument accounts for relations valid only on the slice. |
| J.1.2–3, pp. 176–177 | [IndependentReadings](AppendixJ/IndependentReadings.lean), [SliceDimension](AppendixJ/SliceDimension.lean), [ConeDimension](AppendixJ/ConeDimension.lean), and [ChartDimension](AppendixJ/ChartDimension.lean) | The derivatives dual to the selected readings give algebraic independence. Separation, finite generation, and scalar derivations give algebraicity over these readings. Changing pivots preserves the field. |
| J.1.3, p. 177 | [FamilyDimension](integration/FamilyDimension.lean) | `cone_dimension_at` and `chart_dimension_at` equate local Krull dimension with the corresponding Jacobian kernel count at the indicated closed points. The cone is the selected family, away from its vertex. The argument does not assert scheme smoothness of the ambient compatibility locus. |
| J.3.2–3, pp. 189–190 | [SecantRows](AppendixJ/SecantRows.lean), [CurveParameter](AppendixJ/CurveParameter.lean), and [LocalPowers](AppendixJ/LocalPowers.lean) | In dimension one a centered reading generates the residue kernel. Noetherianity gives a unit times a power for every nonzero regular function. Any nonzero field element or its inverse is regular there. |
| J.3.2–3, pp. 189–190 | [RegularDerivative](AppendixJ/RegularDerivative.lean), [LogarithmicOrder](AppendixJ/LogarithmicOrder.lean), and [ProjectiveResidues](AppendixJ/ProjectiveResidues.lean) | The normalized derivation is unique. The local coordinate derivative preserves the ring. Under the residue hypotheses, logarithmic residues give integral orders, detect units, and have zero sum on principal divisors. |
| J.S2 and J.S1, pp. 189–192, 175, and 202 | [ProjectiveCurve](AppendixJ/ProjectiveCurve.lean) and [ProjectiveReduction](integration/ProjectiveReduction.lean) | The projective facts and the remaining inputs supply the earlier slice theorem. This removes separate assumptions of global invertibility, normalized derivations, curve orders, and the principal-divisor theorem. |

### Hypotheses at stage 15

* **Projective geometry.** Establish the nonzero trace and boundary rule in `ScaleTrace` and supply the Whitney and intersection identities in `IntersectionInput`. Constancy alone does not prove the positive trace.
* **Curve residues.** For the moving curve, construct complex-linear residues on coefficients of forms evaluated on the common derivation. Local requirements are vanishing on regular differentials and residue one for the logarithmic differential of the chosen centered parameter. The global requirements are finite support and zero total. `ProjectiveResidues` states exactly these conditions. The order argument uses them.
* **Constant and cylindrical states.** The tests at the constant states, the local dimension bounds on the finite chart and at infinity, changes of labels, and the requisite lifts from good reduction remain open. The computational witnesses are external.

### Verification scope

The [record](evidence/checks-stage-15.txt) covers a fresh standalone build of 175 modules and the 25 integration modules in the `--coframe` check. The latter audit reached 138 theorems over 541 freshly compiled main prerequisites. The four earlier implications in [ClassificationAssembly](integration/ClassificationAssembly.lean) were carried forward. The [projective tests](tests/Projective.lean) check the pole sign, scalar units, and exclusion of higher weights from the bracket pivots. All source and line counts are in [growth.tsv](evidence/growth.tsv).

## Stage 14 · Tangent frames on the minimal family

[paper_dimension_from_slices](integration/FamilyReduction.lean) reaches `Frame.DimensionBound d` given the simple spectrum and `SliceInputs d`. Its ordered form uses the original decreasing, positive, product-one convention. [paper_family_cylinder_from_slices](integration/FamilyReduction.lean) gives conditional J.S2 on the chosen family and the component. J.S1 remains open.

### What is proved

| Printed passage | New Lean results | Mathematical scope |
|---|---|---|
| J.1.2, pp. 176–177 | [family_projective_reading](integration/FamilySections.lean), [ProjectiveReadings](AppendixJ/ProjectiveReadings.lean) | The first surviving weight-one coordinate selects one representative per nonvertex orbit, even on overlaps. |
| J.1.2–3, pp. 176–177 | [family_normalized_field](integration/FamilySections.lean), [NormalizedField](AppendixJ/NormalizedField.lean) | Normalize the generic point in the fraction field of the family. Pass to the intermediate field generated by its normalized readings. The scale orbit still detects exactly the family ideal. |
| J.1.2–3, pp. 176–177 | [OrbitSpecialization](AppendixJ/OrbitSpecialization.lean), [FractionResidue](AppendixJ/FractionResidue.lean) | Clearing one power of the local bracket transports relations to the closed slice. Polynomial fractions with surviving denominators give a local ring, a well-defined residue homomorphism, and the unit test. |
| J.1.3, p. 177 | [JacobianTransport](AppendixJ/JacobianTransport.lean), [family_jacobian_fixed](integration/FamilyJacobian.lean) | Use a finite generating family for the ideal of the selected cone. Differentiating the relations gives row and column operations on its Jacobian. Every minor ideal is differential. Minimality gives constant rank off the vertex. |
| J.1.3, p. 177 | [TangentAxes](AppendixJ/TangentAxes.lean), [TangentCoordinates](AppendixJ/TangentCoordinates.lean), [TangentImmersion](AppendixJ/TangentImmersion.lean) | The kernel with the bracket fixed has dimension 16 minus the Jacobian rank. Select axes, invert their coordinate projection, adjoin Euler, and resolve the spatial fields. This includes tangent dimension zero. |
| J.1.3–4, p. 177 | [RegularTangent](AppendixJ/RegularTangent.lean), [FamilyWeights](integration/FamilyWeights.lean), [SliceTransition](AppendixJ/SliceTransition.lean) | Choose the axes at a closed point. A unit minor of the augmented Jacobian makes the inverse basis regular. The actual graded equations give the weighted tangent action, the invertible change of basis, and the logarithmic row. |
| J.1.4 and J.2.6, pp. 177 and 185–186 | [TransitionColumns](AppendixJ/TransitionColumns.lean), [SliceCover](AppendixJ/SliceCover.lean) | The horizontal and vertical formulas are regular and their residues are the closed-point columns. The atlas uses the global unit property below. The local unit and logarithmic tests follow from the construction. |
| J.3.2–3, pp. 189–190 | [SliceDifferentiation](AppendixJ/SliceDifferentiation.lean), [SliceGeometry](AppendixJ/SliceGeometry.lean) | For a derivation taking one chosen coordinate to one in dimension one, all reading derivatives, the local coordinate derivatives, and the logarithmic changes are determined. Regularity of the nine bracket readings follows from their weight. |
| J.S2 and J.S1, pp. 189–192, 175, and 202 | [FamilyReduction](integration/FamilyReduction.lean) | The normalized field, regular charts, and compatible bases feed the conditional incidence and dimension proofs. No local frame, immersion, transition matrix, or residue map has to be postulated in the new interface. |

### Hypotheses at stage 14

* **Tangent dimension.** Constant rank yields the dimension of the kernel used by the linear algebra. A proof identifying it with geometric dimension and a separate proof of smoothness are still outstanding. No assertion of smoothness is implicit in the count of tangent coordinates.
* **Global geometry.** [SliceObligations](integration/FamilyReduction.lean) asks for the global unit property on a generated normalized field. A nonzero rational function regular at every chosen point must have regular inverse everywhere. For every chosen family differential and compatible set of frames the geometric inputs in [SliceInvariants](AppendixJ/SliceGeometry.lean) include a top trace with its nonvanishing and boundary rules, and the applicable intersection or scalar curve data at spatial rank two. Constructing the trace, justifying the Whitney and intersection rules, or supplying a normalized derivation, orders, places, principal divisor law, and residues remain separate tasks.
* **Arithmetic and local geometry.** [SliceInputs](integration/FamilyReduction.lean) also asks for the tangent minor test at constant states on oversized components and the local upper bounds at finite mixing and infinity. The existing identities, label transport, and lifting obligations are unchanged. No new computational certificate was needed.

### Verification scope

The 158 standalone modules were built from source. The integration check covered 23 modules and all 125 integration theorems outside [ClassificationAssembly](integration/ClassificationAssembly.lean), with 541 original modules compiled into a separate directory. The four earlier classification theorems and the full main count are carried forward. See the [record](evidence/checks-stage-14.txt) for the axiom audits and regression checks. The previous stage is preserved in [checks-stage-13.txt](evidence/checks-stage-13.txt).

## Stage 13 · The original coframe, minimal family, and dimension target

[paper_dimension_of_geometry](integration/CoframeDimension.lean) concludes `Frame.DimensionBound d` on the **original** paper ideal. It takes a simple nonzero spectrum and `PaperInputs d`. [ordered_dimension_of_geometry](integration/CoframeDimension.lean) specializes this implication to the decreasing, positive, product-one convention of the classification. These implications still have open premises. Theorem J.S1 remains open.

| Printed passage | Lean result | Scope |
|---|---|---|
| G.1.1, pp. 113–115, and J.2.2, p. 183 | [complex_reading_solve](integration/CoframeRecovery.lean) upgrades the real recovery theorem to arbitrary complex data by dimension and real linearity. [circuit_selected](integration/CoframeCircuit.lean) identifies the six first derivatives and two second derivatives of G.1.1. [circuit_spatial_coframe](integration/CoframeGeometry.lean) gives the 21 signed equations. | All complex states. No patch or compatibility hypothesis. [MetricRescaling](AppendixJ/MetricRescaling.lean) divides the metric by the middle entry. The principal labels remain fixed. |
| J.1.2–3, pp. 176–177 | [CoframeQuotient](integration/CoframeQuotient.lean) identifies the three spatial columns, the Euler column, and the bracket law in the original quotient. [coframe_fixed_ranks](integration/CoframeFamily.lean) proves constancy of both evaluated ranks for any minimal punctured family. | The existing minimal-prime and scale results provide a nonempty invariant family on every oversized component. The rank comparison works even at singular closed points. |
| J.1.3–4 and J.2.6, pp. 177 and 185–186 | [augmented_rank](AppendixJ/ScaleFiberRank.lean) identifies the augmented kernel with the projected kernel. [ScaleFiberPivot](AppendixJ/ScaleFiberPivot.lean) lifts nonzero residue minors to units. [scale_ranks_of_fibers](AppendixJ/ScaleFibers.lean) produces all projected, full, and rank-two pivots. | The generic tangent immersion and the regular columns with compatible closed tangent immersions are inputs. A single pair of constant ranks suffices. |
| J.1.9, pp. 181–182 | [CenterPivot](AppendixJ/SpatialZero.lean) allows any invertible block of fourteen necessary equations. [paper_center_pivot](integration/CoframeIncidence.lean) proves that the two specified tests suffice, using actual seed membership and the redundant-row input. | The determinant arithmetic remains external. The normalizations in the sign proof use increasing labels. A change of labels on the coframe does not automatically identify the selected derivatives or the minors. |
| J.3.2–3, pp. 189–190 | [ScaleChain](AppendixJ/ScaleChain.lean) extends the coordinate rule to the quotient. [tangent_bracket](AppendixJ/ScaleTangent.lean) separates both commutator identities. [curve_of_chart_action](AppendixJ/ScaleCurveData.lean) constructs the moving frame and its readings. | One scalar tangent direction, differential coordinates, divisor and residue laws, and regular weight-one readings suffice. The tangent and Euler columns have to realize the chart. The Lie algebra comes from the original component. |
| J.S2 and J.3.6, pp. 189–192 | [family_meets_cylinder](AppendixJ/ScaleFamily.lean) supplies the geometric implication. [paper_family_cylinder](integration/CoframeIncidence.lean) produces a nonzero cylinder on that family and its component. [paper_component_cylinder](integration/CoframeIncidence.lean) selects a family. | A center pivot and the remaining geometry below are required. No prescribed rank, cylinder point, Euler lift, frame identities, or pivot cover occur among the inputs. |
| J.S1, pp. 175 and 202 | [CoframeDimension](integration/CoframeDimension.lean) obtains the original dimension bound and the cylinder chart tests used by the classification. | The local estimates below are still hypotheses. No analytic regularity theorem is used by this algebraic implication. |

### Premises at stage 13

1. **At constant states.** Give an invertible fourteen-row tangent minor through each normalized Heisenberg point of a candidate oversized component. This includes the coefficient identities when using the registered calculations and their justification in the chosen labels.
2. **On the projective family.** Construct [FamilyGeometry](AppendixJ/ScaleFamily.lean) on the minimal family. This requires the scale atlas and its local and global unit properties, the tangent immersion, regular spatial columns on the charts with compatible residue evaluations, and the nonzero logarithmic top trace with its boundary rule. The local minor choices and moving Lie identities have been removed from the input list.
3. **Only at spatial rank two.** In dimension at least two justify the intersection and Whitney rules. In dimension one supply [ScaleCurveData](AppendixJ/ScaleCurveData.lean), including scalar differentiation of the chart entries, regularity of the nine bracket readings in local frames, orders, the principal divisor law, and scalar residues. The proofs then construct the moving equations and exclude this branch.
4. **At the cylinders.** Establish the local upper bound on all three normalized mixing lines, including infinity. The component, relative, and exceptional tests have conditional proofs. The actual row identities, coverage, relabeling, and characteristic-zero lifting steps remain. See the status by passage in the [guide](Progress.pdf).

### Build scope

The standalone build and optional integration build are separate. The latter has a `--coframe` mode covering all 19 mathematical modules through the ordered dimension implication. It excludes the four pre-existing classification theorems collected in [ClassificationAssembly](integration/ClassificationAssembly.lean). Their statements and proofs are unchanged. No main source or external certificate changed. The [checks](evidence/checks-stage-13.txt) distinguish the current audit from earlier runs.

## Stage 12 · Conditional cylinder incidence

[component_meets_cylinder](AppendixJ/ScaleComponent.lean) starts with a prime component ideal $I$ in the seventeen-coordinate complex polynomial ring, with transcendence degree greater than three, and a family ideal $Z$ containing $I$. For an ordered simple positive spectrum and the explicit hypotheses below it produces a labeled cylinder with a nonzero parameter pair in both zero loci. Its proof does not assume a cylinder, a spatial rank value, an Euler lift, a curve degree, or a common center. The earlier integration project has yet to supply the full list of hypotheses on the original family. The overall dimension bound J.S1 is open.

| Printed passage | Lean proof | What is used |
|---|---|---|
| J.1.3, p. 177 | [ScaleSpecialization](AppendixJ/ScaleSpecialization.lean) preserves a nonzero polynomial when specializing a field-valued point to a complex one. Keeping a full minor and a nonzero coordinate transfers constant ranks. [ScaleImmersion](AppendixJ/ScaleImmersion.lean) identifies both ranks on the tangent chart. | A polynomial matrix, constant ranks on the punctured family, and an injective tangent map with the indicated field and Euler columns. A normalized chart may have a kernel on the polynomial ring. |
| J.1.4, p. 177 | [ScaleConnection](AppendixJ/ScaleConnection.lean) extends the vertical row regularly on each full pivot under transversality. [ScaleTrace](AppendixJ/ScaleTrace.lean) proves invariance of the top logarithmic product under local corrections. [ScaleProjection](AppendixJ/ScaleProjection.lean) forces an Euler lift. | A regular chart atlas, rank pivots, and a trace with the two rules below. This is a Čech calculation in place of the analytic curvature construction. |
| J.1.10–11, p. 182 | [ScaleRank](AppendixJ/ScaleRank.lean) excludes a unique lift by its inverse weight and constructs two independent generators. [ScaleTransfer](AppendixJ/ScaleTransfer.lean) uses equality of the two ranks to pass the Euler direction to a closed state. | Regularity of the bracket section, regular logarithmic derivatives of units, and the global unit property. Dimension zero is included. |
| J.2.6, pp. 185–186 | [FlagPivot](AppendixJ/FlagPivot.lean) selects the scale row and a projected row. [FlagExact](AppendixJ/FlagExact.lean) proves local surjectivity and the two kernels over the regular rings. [FlagDescent](AppendixJ/FlagDescent.lean) proves the transition laws and cocycles. | At rank two a regular two-row minor must be a unit at every point. The formalism uses local subrings of one function field. Identification with the bundles on the projective family is still required. |
| J.2.6 and J.3.2, pp. 185–186 and 189–190 | [FlagChern](AppendixJ/FlagChern.lean) gives the first Chern relations from transition determinants. [FlagDimension](AppendixJ/FlagDimension.lean) forces dimension one. [FlagDegree](AppendixJ/FlagDegree.lean) independently derives the numerical relations and signs on the curve. | Only dimension at least two invokes the second-degree Whitney identities and intersection signs. The curve computation uses orders and regularity directly. |
| J.2.7 and J.3.2–3, pp. 186 and 189–190 | [FlagDifferential](AppendixJ/FlagDifferential.lean) realizes the charts and lifts in the derivation frame. [FlagConstants](AppendixJ/FlagConstants.lean) derives the spatial constants and horizontal residue laws. [FlagObstruction](AppendixJ/FlagObstruction.lean) proves the pressure bound and excludes rank two. | Scalar residues and the local differential coordinates are sufficient. The pressure application uses closed regular pressure rows. Incidence uses no pressure descent hypothesis. |
| J.S2, pp. 189–192 | [ScaleBracket](AppendixJ/ScaleBracket.lean) checks the signed derivative components, the Koszul rows, and the weighted derivatives. [ScaleCoframe](AppendixJ/ScaleCoframe.lean) transfers all three Jacobi and both sets of six curvature rows. [ScaleIncidence](AppendixJ/ScaleIncidence.lean) joins the three cases. | One set of coframe equations on the punctured family suffices. The original component still has to provide those equations. |

### Inputs at stage 12

1. **Component and family.** Use the earlier minimal-family construction with its fixed ranks. Identify the two polynomial field matrices, the quotient Euler and Lie identities, the selected derivatives, the coframe equations, scale invariance, and the two normalized Heisenberg minor tests. The theorem is formulated for arbitrary ideals and matrices satisfying these hypotheses.
2. **Scale charts.** Supply the smooth tangent immersion and the local rings of [ScaleAtlas](AppendixJ/ScaleChern.lean). Verify the regular local rows and full pivots of `ScaleRanks`. A globally regular nonzero rational function has a regular inverse. The trace on top products must be nonzero on the uncorrected logarithmic product and vanish on products with a single coboundary and the other factors closed. Lean proves the invariance under changing all representatives. The comparison with the ample top intersection on the actual family is open.
3. **Rank two.** Supply the two-row minor cover. In dimension at least two, interpret the determinant transitions as first classes, justify additivity and triviality on changes by local units, apply the two second-degree Whitney identities, and supply the intersection signs. The formal class rule is written on nonvanishing transition arrays and the trace is additive on cochains. An implementation via a rational class ring may extend these maps from cocycles and the relevant cochains. No such extension is asserted here.
4. **Only after dimension one.** Supply [CurveRealization](AppendixJ/FlagObstruction.lean), including the local orders and principal divisor law, a finite choice among nine bracket trivializations, the unit test for the scale coefficient, and a scalar differential basis with local parameters. The order, regularity, and sum laws for ordinary residues and the complex residue field are inputs. Identify the signed bracket readings and the derivatives of the first nine slots. The two vertical triples, degrees, and horizontal residue laws of stage 11 are then outputs.
5. **After incidence.** Identify the local row and certificate inputs on all required charts, including label changes, exceptional specialization, and the missing-point distinction. J.S2 alone does not imply the upper bound of J.S1.

## Stage 11 · Exclusion of the moving curve under geometric hypotheses

The theorem [moving_curve_excluded](AppendixJ/CurveExclusion.lean) proves that the data below lead to a contradiction. It addresses the moving alternative in J.S2. The argument starts with a rational frame on the proposed curve. It derives the rate and the obstruction to the center, including the case of two translations. It uses no pressure hypothesis and no external calculation.

| Printed passage | What Lean proves | Scope |
|---|---|---|
| J.2.7, p. 186 | [curve_pressure_rank](AppendixJ/CurvePressure.lean) bounds the rank of any finite family of closed regular pressure rows by one. Each row vanishes on the full vertical plane. | This independent consequence of the transport and residue argument requires no flatness equations. The canonical pencil and its degree remain open. |
| J.2.8, p. 187 | [CurveConnection.lean](AppendixJ/CurveConnection.lean) gives the transport law for the contracted connection. | The separate assertions about pitch and nilpotence are outside this proof. |
| J.3.2–3, pp. 189–190 | [CurveCharts.lean](AppendixJ/CurveCharts.lean) derives the kernel line and the local corrections to an Euler lift. [CurveRate.lean](AppendixJ/CurveRate.lean) and [CurveDegree.lean](AppendixJ/CurveDegree.lean) derive the logarithmic residue identity and the constant rate $λ=-1-j/ℓ$ with $ℓ>0$ and $j≥0$. | Uses the general residue and degree laws below. In particular, the residue identity specific to the frame is proved. |
| J.3.4, pp. 190–191 | [CurveFlat.lean](AppendixJ/CurveFlat.lean) recovers full flatness for each ruler using Jacobi, Bianchi, and skew symmetry. Contraction gives the commutator and displacement equations. For two translations, [CurveTranslation.lean](AppendixJ/CurveTranslation.lean) forces the kernel degree to be zero, contrary to $-ℓ-j<0$. | The angular eigenvector can be null. |
| J.3.5, p. 191 | [MovingInverse.lean](AppendixJ/MovingInverse.lean) and [CurveCenter.lean](AppendixJ/CurveCenter.lean) give an inverse formula and a center independent of the lift. [CurveRegular.lean](AppendixJ/CurveRegular.lean) shows the center is regular in every local scale frame. A nonzero coordinate would violate the principal divisor theorem. | The local argument allows a zero of the angular part. No everywhere nonvanishing rotation or global choice of a regular Euler lift is required. |

### Inputs to the stage 11 theorem

Stage 12 constructs several of these from the hypotheses listed above.

1. Starting on the minimal invariant family, establish the scale lift and identify the coframe on the original quotient. Pass from the sequences on the fibers to bundles and justify the dimension and intersection argument of J.2.6.
2. For the resulting complete curve, provide the field over ℂ and [CurveOrders](AppendixJ/CurveOrders.lean), including the regular rings, orders, and the principal divisor theorem. Supply [CurveLines](AppendixJ/CurveDegree.lean) with meromorphic frames, finite divisors, the degree identities $p+j=0$ and $k+ℓ=p$, and the two degree signs.
3. Give [CurveFrame](AppendixJ/CurveFrame.lean) with the bracket identities, vertical lifts with scale components one and zero, regular spatial structure coefficients, and [MovingCharts](AppendixJ/CurveCharts.lean). At each place two regular rows have a unit minor. The omitted coordinate of the kernel generator fixes the local frame coefficient.
4. Verify [CurveResidues](AppendixJ/CurveResidues.lean). Spatial constants must be complex constants. Residues are linear, take logarithmic differentials to orders, vanish on regular horizontal forms, and sum to zero on horizontal forms of finite residue support.
5. Identify the three Jacobi components on the alternating triple and the six curvature components per ruler. In the normalized second ruler $diag(s,1,u)$ the moving theorem uses $s,u≠0$ and $u≠1$. For the separate pressure result identify the closed regular rows.

## Stage 10 · The stationary alternative and the moving fibers

For a simple pair of rulers the solutions of the stationary system with the eight selected readings and a nonzero state are exactly the three labeled cylinder families with nonzero parameter pair. In [RayConverse.lean](AppendixJ/RayConverse.lean), `stationary_cylinder_iff` gives both implications. In [RayCylinder.lean](AppendixJ/RayCylinder.lean), `rank_one_cylinder` applies the classification to evaluated derivations on a polynomial quotient. Its inputs are a surjective presentation, point evaluation, a nonvertex state, the weighted Euler identity and homogeneity, the commutator and coframe equations, spatial rank one, and a spatial lift of Euler. No certified arithmetic or incidence hypothesis enters the algebra.

| Printed passage | Lean result | Scope |
|---|---|---|
| J.2.1–2, pp. 182–183 | `stationary_to_ray` puts the curvature equations into cyclic order, retaining the scale derivatives. It derives the trace and all three pressure characters from Jacobi and the two pressure rows. | Applies to a nonzero rate and a nonsingular diagonal second ruler with distinct entries. |
| J.2.3, pp. 183–184 | `zero_commutator_rate` and its cyclic forms exclude zero commutator. `ray_half_trace_excluded` rules out the half-trace case without division by a squared norm. | The direct coordinate proof establishes the required exclusions independently of the separate normal forms (R1) and (R2). |
| J.2.4, p. 184 | `character_line` uses any nonzero minor of the rate and a second character. `line_pressure_rows` proves (R3) without dividing by entries of the commutator vector. `line_missing_index` and `line_ray_shape` resolve all three supports. | The two curvature blocks replace the normal-form deductions (R4) and (R5). The proof includes null directions. |
| J.2.5, p. 185 | `rate_only_shape` handles the case where every character is a rate multiple. `ray_system_shape` exhausts all brackets. `ray_readings` removes the vertex and determines the eight remaining coordinates. | Cyclic changes of coordinates permute both the rates and the second ruler. |
| J.2.1–5, pp. 182–185 | `cylinder_spatial_coframe`, `ray_matrix_rank`, and `cylinder_unique` verify the converse, rank, Euler lift, and uniqueness for a nonzero parameter pair. | This is a statement about readings and rates. The pointwise identities on the original quotient and the geometric construction of the lift are still needed. |
| J.2.6, pp. 185–186, and J.3.2, pp. 189–190 | `cylinder_or_projected_line` separates the two cases given the Euler lift and rank bound. `moving_fiber_sequences` and `moving_fiber_dimensions` give exactness and dimensions at a point. `moving_whitney_relation` and `moving_dimension_one` give (R6) and the intersection argument from their inputs. | The sequences are proved on vector spaces. Descent to vector bundles, Whitney identities for these bundles, positive dimension, and the intersection signs are still required. |

### How the exhaustion works

In the cyclic column order $12,20,01$, two independent characters force the bracket $C$ to have the form $bv^T$. All three forces annihilate $b$ because flatness rules out $C=0$. If every entry of $b$ is active, (R3) gives $k=-2(b \times v)/3$. In [RayHalfTrace.lean](AppendixJ/RayHalfTrace.lean) the curvature trace, the action on the cross product, and two contractions force both vectors to be null and mutually orthogonal. The alternating minors vanish, contrary to the nonzero rate. [RayCoordinate.lean](AppendixJ/RayCoordinate.lean) treats the remaining supports using both metrics.

If there is no second independent character, the argument uses the three possible supports of the rate. With two active entries the mixed equations leave amplitudes $0$ and $-1/3$. The latter requires a planar vector null for two distinct metric ratios. The one-entry case reduces to [RayPlane.lean](AppendixJ/RayPlane.lean). In both parts of the proof the only additional candidate is a zero bracket, which makes every selected reading zero. For axis 2 the surviving bracket is $(-k_1,k_0,0)$, and slot 9 is $k_1k_0$. Both unmixed endpoints are included.

## Stage 9 · From spatial rank to the stationary frame

Stage 8 gave conditional local bounds after incidence. Stage 9 moves back to the problem of establishing incidence. Earlier proofs constructed four simultaneous null centers and showed that each gives a flat Heisenberg state. The converse recovers such a center from every nonzero solution of the constant equations. No determinant calculation is used in this converse.

| Printed passage | What Lean proves | Remaining input |
|---|---|---|
| J.1.5, pp. 177–178, Table 21 | `off_axis_unique` and `higher_rows_injective` give at most one full lift off the axes. On the three axes, `axis_kernel` leaves respectively $q_5,q_3,q_0$. An affine dependence of the higher readings on that slot and the equation with quadratic coefficient 8 permit at most two lifts, by `generator_lifts_bound`. | Identify the displayed row actions, the right-hand sides, and the prolonged equation with the circuit. The fixed benchmark in J.1.6 is separate. |
| J.1.7–J.1.8, pp. 179–181 | `constant_jet_iff_ray` proves both directions for the 21 equations with vanishing derivative readings. `four_constant_jets` counts the normalized 17-tuples. `constant_all_twisting` and `no_real_constant_jet` give full twist and real exclusion. `center_pressure_separation` covers arbitrary complex pressure combinations. | These results on `ConstantJet` require no computational input. To apply them to the original ideal, identify its spatial derivatives with `SpatialCoframe`. |
| J.1.9, pp. 181–182 | `rank_zero_heisenberg` uses the vanishing of the spatial matrix to kill all eight derivative readings. `rank_zero_component_bound` normalizes in the same prime component, then selects the ordinary or progression minor. `oversized_spatial_rank_pos` gives the contrapositive. | Provide the pointwise coframe, scale stability, and `CenterTests` on that component. The latter asks only for selected relations and a nonzero determinant at normalized centers actually on the component. The two existing minor calculations remain external. |
| J.1.10–J.1.11, p. 182 | `two_spatial_generators` gives independent kernel and dilation directions. In rank two the kernel is a line. In rank one `rank_one_rates` determines proportionality to Euler, and `stationary_selected_slots` reads the derivative entries. | Derive the rank bound and Euler lift by the projective argument of J.1.4. |
| J.2.2, p. 183 | `rank_one_stationary_system` derives the rescaled Jacobi and pressure identities, the character of the rate, and both flatness systems on a polynomial quotient. | Supply the pointwise coframe, Euler and bracket identities, rank one, and the Euler lift on the original family. The classification is proved in stage 10. |

### The algebraic converse

The proof in [ConstantCoframe.lean](AppendixJ/ConstantCoframe.lean) starts with the three Jacobi, six pressure, and twelve curvature rows. A mixed curvature numerator is reduced using Jacobi. The proof uses direct cyclic elimination in place of the manuscript's derived-algebra split. In column order $12,20,01$, the bracket matrix has rows $(x,l,t)$, $(m,y,p)$, and $(r,q,z)$. [ConstantTraces.lean](AppendixJ/ConstantTraces.lean) proves $p=q$, $r=t$, and $l=m$. Pressure closure now kills the off-diagonal cofactors.

[ConstantMinors.lean](AppendixJ/ConstantMinors.lean) uses both rulers to exclude a nonzero diagonal matrix. The mixed equations give $x+y+z=sx+y+uz=0$. Adding two sectional equations gives $4p^2=x^2-(y-z)^2=4yz$. Its cyclic companions kill the other two principal cofactors. [ConstantNormalization.lean](AppendixJ/ConstantNormalization.lean) proves that a nonvertex state has $x$ nonzero. The full matrix equals $x b b^{T}$ with $b=(1,l/x,r/x)^{T}$. [ConstantClassification.lean](AppendixJ/ConstantClassification.lean) reconstructs all seventeen readings and proves the converse. In the fixed signed frame the slice with slot 6 equal to one is in bijection with the four normalized centers.

### The stationary equations

In [StationaryDerivations.lean](AppendixJ/StationaryDerivations.lean), `proportional_at_point` extends equality of evaluated derivations from generators to every element of a polynomial quotient. Euler homogeneity then gives `stationary_commutator` without differentiating a rate known only at one point. In [StationaryFrame.lean](AppendixJ/StationaryFrame.lean) the bracket $C(X,Y)=B(X,Y)-k(X)Y+k(Y)X$ satisfies Jacobi and the two pressure characters. [StationaryCurvature.lean](AppendixJ/StationaryCurvature.lean) retains both scale derivatives in curvature, $k_i\Gamma_j-k_j\Gamma_i$. The stationary classification appears above.

## Stage 8 and earlier results

## From the cylinder sections to a component bound

Fix a prime ideal $I$ in the polynomial ring on the seventeen complex readings. At a cylinder point on its zero set, the new theorems bound the transcendence degree of the quotient by three, conditional on the specified local data. They can be applied before identifying $I$ with a minimal prime of the compatibility ideal. The final instantiation on that ideal and the incidence theorem remain open.

| Paper passage | What Lean proves | Remaining input |
|---|---|---|
| J.S5, §§J.7.2–J.7.4 | `section_rows_of_graph` transfers a corrected graph through the cubic error. `section_free_generate` uses the two signed cuts, an invertible pivot, and Nakayama to generate the entire normal ideal from the free coordinates. `section_transverse_nilpotent` forces that ideal to be nilpotent. | Identify the ambient equations, regularized graph, and homogeneous quadratic rows, including their errors with the mixing coordinate free. Supply the ordered power memberships. |
| §J.3.6, J.S5 | `section_component_bound` passes through the quotient by the scale equation and the two measurements, proves the local bound, and applies the closed-point comparison. `oversized_forces_line` gives the corresponding containment statement. | A point on the line outside this component supplies the separating polynomial in the relative test. The local result permits a singular center. |
| §§J.7.2–J.7.3 | `finite_mixing_component_bound` selects the ordinary or signed chart at any nonzero finite angle. On the negative collision the scalar exchange takes $b=11$ to $1/11$. | Supply the row data on their denominator domains, the component isomorphism and rows after exchange, and the two positive-sign collision inputs below. |
| §J.6.5 | `collision_plane_of_squares` leaves $x=z_2$ and $T=z_{15}$. The mixed quartic makes one amplitude zero. Each pure-axis restriction forces the other to vanish. `collision_component_bound` proves the bound with angle and scale fixed and $z_4=0$, without requiring a point outside the component. | Supply the five square memberships, the quartic identities, and the respective order-two and order-four estimates. |
| Table 26 | `collision_pole_iff` reduces failure of the product of five denominator factors to $9-26u+9u^2=0$ or $1-6u+u^2=0$ at a positive spectrum. `collision_bound_on_cover` uses the quartics elsewhere. | A lifted layer in the complex component ring at either possible pole. The finite-field receipt alone does not supply this hypothesis. |
| §J.7.4, Table 27 | `endpoint_component_bound` selects one of three sections at zero mixing or the fourth section at $h=2$. The fourth pivot cannot vanish on the positive locus. | The one-sided elimination consequence, the four sets of specialized rows on their domains, and a separating point. Treating infinity by changing axes still requires the geometric identification. |

In the relative test, $z_9$ is measured from the current cylinder and the angle is free. At the fixed-angle collision the displacement is taken from the center itself. These are different quotients. In particular, the quartic argument does not put a fourth equation into the relative section.

### A reduction in the good-reduction work

At the positive-sign collision, $u a^2=-1$ with $u>0$. Multiplying an even quartic $m a^4+n a^2+k$ by $u^2$ gives $m-nu+ku^2$. The first factor in Table 26 gives $84+1325u+84u^2>0$. The product of the two factors with linear terms gives $1+6u+u^2>0$. The other two factors give exactly the alternatives above. This narrows the necessary lifts on the positive locus. The original table and its five specialization records remain available.

### Section data

[SectionLayouts.lean](AppendixJ/SectionLayouts.lean) records the ordinary section, the positive-sign section away from collision, both negative-sign sections, and the four endpoint choices. Each partition includes a coverage proof for all seventeen slots and a check that neither cut relies on the slot eliminated by the other. [CollisionQuartics.lean](AppendixJ/CollisionQuartics.lean) handles the separate fixed-angle section. In a publication checkout, `check.sh` generates 74 Lean examples from the layouts and the witness files. This is an index check. Polynomial multipliers and coefficient identities remain external.

## Spatial ranks on a minimal invariant cone (§J.1.3)

Every positive-dimensional component of the seventeen-coordinate cone at a simple spectrum contains a nonvertex complex point. Inside it, Lean selects a smallest irreducible closed cone preserved by the spatial fields and meeting a bracket chart. At any two nonvertex complex points of this cone, the three-column spatial matrices have the same rank. The two four-column matrices obtained by adjoining the Euler field also have the same rank. The two ranks can differ from one another.

| Step | Checked statement |
|---|---|
| Propagating rank conditions | The commutator identities give transport equations on both indices of each matrix. Differentiating a determinant replaces one row or column at a time. The ideal of all minors of any fixed order stays invariant under each of the three spatial fields and Euler, including at a rank drop. |
| Choosing the family | Noetherianity supplies a maximal invariant prime avoiding at least one bracket. The complex Nullstellensatz supplies a closed point with a nonzero bracket. Each positive-dimensional component is eligible. |
| From one point to every point | If a stable ideal vanishes at a nonvertex point of the selected family, a minimal prime over the radical of the intersection is stable and passes through that point. Maximality forces this prime to be the family's defining prime. Applying this fact to all minor orders determines both numerical ranks. |
| Scaling | The Euler operator descends modulo a stable ideal. Distinct weighted degrees give independent eigenspaces, so the ideal contains every weighted part of its polynomials. Its zero set is preserved by every nonzero complex scale. |

The integration theorems are `positive_component_has_nonvertex`, `component_minimal_family_ranks`, and `minimal_family_scale_closed`. These proofs use the actual frame and Euler derivations, with no computational input. Stage 12 uses constant ranks in its conditional incidence theorem. Smoothness, the trace and intersection inputs, and the remaining identifications are still required on the actual family.

## Cylinder surfaces from stage 6

For each axial label, all seventeen readings of the complex cylinder satisfy the full radical differential ideal at every simple real spectrum with nonzero eigenvalues. Each labeled surface has affine dimension two. The local dimension of the surrounding cone is at least two at every point on it, including both unmixed directions and the common vertex. Appendix J seeks an upper bound of three on the surrounding components.

## Cylinder coordinates and the paper ideal

| Paper passage | Kernel-checked result | Scope |
|---|---|---|
| §J.2.1, three labeled families | `cylinderState` records the two nonzero bracket slots, their one potentially nonzero selected derivative, and the two vanishing higher readings. The active brackets recover both parameters. Different axes meet only at the vertex. | Valid over any commutative ring. The third-axis finite chart agrees with the point used by the ordinary local calculation. |
| §J.2.1 and the compatibility construction | `cylinder_raw_rows` checks the three Jacobi equations, six curvature equations for each of the two rulers, and six pressure equations. `real_cylinder_in_cone` applies the original smooth compatibility theorem to propagate these identities to every prescribed differentiation word. | The proof uses auxiliary polynomial test fields with the required bracket identity. It establishes membership of jets in the algebraic cone. Physical realization of an arbitrary complex state is a different question. |
| §J.2.1, complex parameters | `cylinder_complexification` uses the infinitely many real values of each bracket parameter in turn. `complex_cylinder_in_cone` proves membership in the original seventeen-coordinate ideal for every pair of complex parameters. | Includes both unmixed endpoints on each projective line and the common affine vertex. This step uses no certificate. |
| §§J.2.1 and J.3.6, dimension | Restriction to the two bracket parameters is surjective. Its kernel is the ideal of the entire cylinder surface and the quotient is a polynomial algebra on two generators. `cylinder_surface_dimension` gives dimension two. `cylinder_point_dimension_lower` gives a local lower bound of two for the ambient paper cone. | At least one minimal component contains the whole surface for each axial label. The proof neither singles out that component nor establishes incidence for an arbitrary oversized component. |
| J.S2 and §J.3.6, normalized tests | `cylinder_bound_from_charts` propagates a local upper bound from a normalized representative to every nonzero scaled representative through component invariance. `classification_of_cylinder_charts` uses the finite chart and its point at infinity on each of the three lines. | Inputs are incidence for every oversized component, upper bounds on all the indicated charts, and Morrey’s analytic interior principle. Membership of the chart points has been proved separately. |

The constructions use the paper's ordered brackets $(01,02,12)$. With parameters $a,b$ in the only active pair, the nonzero quadratic reading is $-ab$. Scaling the parameters by $t$ multiplies the bracket readings by $t$ and the first derivatives by $t^2$. If $b$ is nonzero the normalized coordinates are $(a/b,1)$. The remaining direction is $(1,0)$. This keeps the mixing coordinate free throughout the local test.

## Closed points and cylinder tests

| Paper passage | Kernel-checked statement | Hypotheses and scope |
|---|---|---|
| §J.3.6, local dimension of an irreducible component | `affine_trdeg_of_closed_point` bounds the transcendence degree of an affine domain from the dimension of its local ring at one rational point. On the paper cone, `point_dimension_eq_global` gives equality of local and global Krull dimensions on the component. | The standalone theorem assumes finite type over a field of characteristic zero. The paper evaluation takes values in ℂ. The point may be singular. |
| §J.3.6, several components at a point | `point_bound_iff_components` tests an ambient dimension bound on precisely the minimal components through that point. A prime chain in the local ring contracts to a chain on any minimal component below its first prime. | Applies to an arbitrary ideal in the paper coordinates, including nonreduced ideals. Components away from the point need no local test. |
| J.S4–J.S5, ordinary cylinders | `separating_cylinder_point` excludes a point of small ambient local dimension from every oversized component. `component_bound_from_two_angles` combines that test at one angle with a component calculation at a second. `ordinary_global_dimension_from_rows` bounds the entire component by three. | The ordinary result takes the same seven pivot rows, homogeneous quadratic rows, six power witnesses, and separating-point hypothesis as the earlier local theorem. The explicit coframe identities and chart domains still need identification. |
| J.S2 and §J.3.6, reduction to cylinders | `dimension_iff_test_on_incidence` gives the equivalence between the global bound and the ambient closed-point tests at a fixed spectrum, conditional on incidence. `cylinder_tests_from_component_germs` accepts tests on the individual component germs. | The stage 6 parametrization supplies the three actual families and their membership. Oversized-component incidence and the local upper bounds are the remaining inputs. |
| Theorems 16.1 and 10.1 | `classification_of_incidence_tests` derives the finite incompressible classification for a C³ germ from Morrey’s analytic interior principle and the preceding incidence and local tests at all ordered positive spectra of product one. | The original classification code is imported by the optional integration check. |

The commutative-algebra proof uses finite Noether normalization. In the polynomial subring, fixing successive coordinates builds a strict prime flag ending at the contraction of the chosen point. Going down lifts that flag beneath the specified prime of the component. The going-down proof embeds the finite domain in the integral closure inside a finite normal extension of its fraction field over the base fraction field. Conjugacy moves a lifted chain to the required endpoint. Its length bounds the normalization rank by the local dimension. This proof uses no computational certificate.

## The four Heisenberg states

For the two rulers with diagonal entries $(1,1,1)$ and $(s,1,u)$, a nonzero jointly null center has nonzero first coordinate. Set that coordinate to one and put $h=(s-1)/(u-1)$. The remaining coordinates satisfy $v^2=h-1$ and $w^2=-h$. In the chamber $0<s<1<u$, the square roots give four normalized centers. The bracket slot with index 6 is one, and slots 7 and 8 recover $v,w$. This distinguishes all four projective representatives in a fixed signed frame. The positive real ruler excludes any nonzero real center.

The proof constructs a connection for each ruler at every such center. Pairing a vector with the center gives a linear form. The connection in a direction is that form times a single skew operator. The operators commute, and the form vanishes on the central bracket. The curvature is therefore zero. The formalization also proves bilinearity, metric compatibility, torsion freeness, centrality of every bracket, and closure and independence of the two displayed pressure rows. Stage 9 proves the converse for the constant coframe equations by the cyclic elimination above.

## From one minor to the whole component

| Passage | Kernel-checked conclusion | Input |
|---|---|---|
| J.1.9, polynomial relations | A nonzero Jacobian minor at a complex point remains nonzero in the prime component’s function field. | The point lies on the component and the chosen polynomial rows belong to its ideal. |
| J.1.9, complementary coordinates | Adjoin the unselected coordinates to the base field. Differentiation of the relations forces every relative derivation to vanish, by invertibility of the pivot block. Universal differentials vanish. Essential finite generation gives a separable algebraic extension, so the number of complementary coordinates bounds transcendence degree. | The coordinate functions generate the function field. This is proved for the fraction field of the affine polynomial quotient. |
| J.1.9, two minors | The ordinary and progression selections each use 14 of 17 columns. The respective complements are $(6,9,13)$ and $(8,9,14)$. The positive chamber coordinates give strictly positive evaluations of the 132-term ordinary table and 15-term progression table after orienting the common signs. | The two polynomial factorizations at the named coframe rows, their coefficient tables, and their agreement up to a unit with the computed determinants. |
| J.1.9, row membership | All 45 third rows and the three retained lower rows come from the original paper ideal, using the empty differentiation word. The progression minor uses only these rows. The ordinary minor uses one extra lower row, numbered 10 in the eleven-row complementary list. | The frame reconstruction identity expresses row 10 as $-(d_1-d_2)/(d_0-d_1)$ times retained row 6 in that list. The registered symbolic audit already checks this identity. |
| J.1.9, exclusion | At a certified state the original component has global Krull dimension at most three. Its weighted scale invariance excludes the entire nonzero orbit from an oversized component. | Identify the registered certificate with the indicated Lean polynomials at the spectrum and sign choice. |

The main declarations are `component_trdeg_of_point_minor`, `heisenberg_input_from_tables`, `heisenberg_component_dimension`, and `heisenberg_ray_excluded`. The argument applies at singular points. The closed-point comparison above also applies to an ordinary cylinder. The numerical determinant computations stay external. The two rational control states in the operator cross-check are not used as an all-spectrum proof.

## The ordinary chart in J.7.2

Let a minimal component pass through a cylinder point with mixing coordinate $a$, and suppose some point of the cylinder line lies outside that component. Work in the component local ring at the center and impose $S_1=1$, $S_2=S_4=0$, using zero-based slot numbers. In the cut ring let $N$ be the ideal of differences from the moving cylinder and $m$ the closed-point ideal. Slot 0 records the mixing parameter and slot 9 is centered at its negative. Thus $S_0-a$ need not vanish after making the cuts.

| Passage | What the Lean kernel checks | Data for the ordinary coframe |
|---|---|---|
| J.7.2, seven pivot equations | An invertible seven-by-seven matrix and the first-order row equations imply that the six free readings generate $N$. The solved slots are 3, 5, 8, 10, 12, 14, 16. | Identify rows 0, 7, 18, 40, 44, 52, 79 of the differentiated circuit and the unit determinant on the applicable ordinary chart. |
| J.S5, joint expansion | Once the corrected pivot graph satisfies the equations modulo $N^3$, substituting it into a necessary polynomial preserves vanishing modulo $N^3$. Terms of degree at least three and changes in degree-two coefficients in $m$ evaluate into $mN^2$. Coefficients may depend on the moving angle. | Identify each necessary polynomial, its corrected graph, and its central quadratic row. Cancellation of linear terms must hold with the angle free. |
| J.7.2, six squares | The successive memberships force the central quadratics to have only the zero solution. The Nullstellensatz puts each normal coordinate in the radical of their ideal. The Rees algebra records normal degree, including all mixed products. Finite generation and Nakayama then give $N^d=0$ for some $d$. | Under the common ordinary chart units, the two existing witnesses cover every complex mixing parameter. When $Hb=M$, the alternative factors give $sM^2+5H^2>0$ after multiplication by $H$, and $50M$ respectively. Supply the specialized square identities on their indicated domains. |
| J.S5, contact along the line | A polynomial in the component ideal separates the missing point. Its restriction to the line is nonzero. At $a$, removing its full root multiplicity leaves a unit. The mixing displacement therefore belongs to the radical of the cuts. | Supply a center on the proposed component and a point of the same cylinder line outside it. |
| J.S5, local dimension | The seventeen centered coordinate functions generate the maximal ideal of the actual localized component ring. Thus the radical of the three cuts equals that maximal ideal. The local height theorem yields affine local Krull dimension at most three. | The closed-point comparison gives the same bound on the whole component. Incidence and coverage of the other charts are still required. |

The local statement is `ordinary_dimension_from_rows`. Its global form is `ordinary_global_dimension_from_rows`. Its row hypotheses can be supplied using `component_quadratic_row`. This direct algebraic proof closes the ordinary local isolation step under the chart hypotheses. The analytic compactness proof in the manuscript remains available. The algebraic extension to the exceptional charts is described above. A general comparison for isolated complex analytic germs remains open.

## Earlier coverage by passage

| Paper passage | Checked result | Boundary of the result |
|---|---|---|
| G.S1, J.1.2–J.1.3 | Each nonvertex point of the actual compatibility cone has a nonzero bracket of weight one. Dividing by its powers gives an explicit scale–slice equivalence. The scale action preserves each individual minimal component, and bracket changes satisfy the ratio identity. | The equivalence is at the level of points. Projective dimension drop, algebraic local triviality, and ampleness still require proofs in this project. |
| J.1.3 | A Noetherian ambient space admits a minimal closed irreducible invariant family within an eligible component. A nonempty closed invariant subset fills that family if it contains an invariant irreducible subset. Applied to rank sublevels, this forces constant rank. | The punctured-cone rank statement is proved above. The descent to the projective variety and the smoothness argument using the singular locus remain open. |
| J.1.8–J.1.9 | Four distinct joint-null brackets have two flat rulers. The 14-row inputs bound the entire component through each certified state. | Exhaustion for the 21 constant equations is proved above. Identify the spatial coframe on the original quotient and the coefficient-level minor inputs. |
| J.3.2–J.3.5 | Stage 11 proves the rate, the common-center equations, and the obstruction for both rotations and translations. | See the explicit geometric inputs above. |
| J.S3–J.S4, J.5.3–J.5.4 | For a fixed spectrum, a nonzero pivot product and obstruction numerator and denominator leave a finite nonzero angle where the conic and cubic have only the zero solution. Pulling back a degree-d obstruction along b = a² gives at most 2d+2 possible parameters including zero and infinity. The degree assumptions 18 and 15 yield 38 and 32. | FixedAngleInput exposes the specialized nonvanishing and identity required from the certificate. The chart-specific identification of the initial forms and passage from analytic isolation to algebraic local isolation remain open. |
| J.S5, J.7.1–J.7.2 | The analytic implicit graph and joint cubic estimate give uniform transverse isolation with mixing free. The direct local-ring argument above gives the ordinary algebraic dimension bound. | Supply the coframe identities and their domains in the formal model. |
| J.7.3–J.7.4 | The two signed rank-loss divisors are disjoint at simple spectra. At s b² = 1 their equations force s = u² with u b = −1 or +1 respectively. At h = 2 the final endpoint denominator is positive in the admissible range. | The conditional section theorems above now apply in the localized polynomial quotient. The coframe, label changes, and lifts must still be identified for the actual cone. |
| Theorem 16.1, J.S1 | In the optional adapter, the original ordered bound is equivalent to a Krull-dimension bound of three on every minimal component of the actual paper ideal, for every ordered positive spectrum of product one. | This equivalence identifies the target. The proof that every such component satisfies it is still open. |

The general local height theorem also applies to singular and nonreduced sections. For J.6.5 a vanishing Hilbert layer gives local isolation by Nakayama. The reduction theorem still requires an identified integral presentation and a lifted point at the places needed on the positive locus.

## Current size

| Scope | Stage 42 theorems | Stage 43 theorems | Stage 42 Lean lines | Stage 43 Lean lines |
|---|---:|---:|---:|---:|
| Standalone mathematics | 5,153 | 5,224 | 113,715 | 127,120 |
| Integration | 246 | 246 | 3,517 | 3,517 |
| Imports, audits, and tests | — | — | 2,753 | 2,920 |
| **Appendix J package** | **5,399** | **5,470** | **119,985** | **133,557** |

Stage 43 adds 71 theorems in 8,688 new mapped declarations and 13,572 physical lines. Of the new declarations, 6,679 are scalar definitions in the shared coefficient tables. The [full standalone audit](evidence/checks-stage-43.txt) covers all 22,332 mapped declarations. The [preceding record](evidence/checks-stage-42.txt) describes Stage 42.

## Current computational interfaces

The full release supplies the Python registry, its input digests, and replay receipts. They identify the external calculations. Every standalone Lean theorem with a computational premise takes it as an explicit parameter.

| Registered calculation | Use at this stage |
|---|---|
| cylinder-angle-relative | Lean proves the nine quadratic comparisons, the corrected binary cubic, and the fixed-angle separation used for J.S3. The 32-direction refinement in J.S4 is separate. |
| cylinder-endpoints-E4 | Lean proves all 58 successive powers across the moving tables, both negative sections, and endpoint elimination. At zero mixing all 40 comparisons and all four sections are proved. |
| moving-curve-center | Lean derives the common-center identities and the obstruction directly from the coframe and curve hypotheses. The registered calculation is an independent check. |
| symmetry-boundary, stationary-cylinder-ray, reselect-symmetry-minors | Lean derives the equations, computes both selected Jacobian minors, proves the Heisenberg tangent bound, and obtains cylinder incidence. The scripts give independent checks. |
| cylinder-normal-sections, cylinder-collision-E3 | Both quartics follow from the coframe on the full positive collision locus, including the exceptional values. The registered E3 calculation and its specializations remain independent checks. |

See [page 125](Progress.pdf#page=125) for the local criterion in the original ring and [pages 126–131](Progress.pdf#page=126) for the endpoint proof. [Pages 132–139](Progress.pdf#page=132) treat the two additional points. [Page 140](Progress.pdf#page=140) explains the dimension bound.
