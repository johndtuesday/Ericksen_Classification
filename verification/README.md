# Computational checks for Ericksen’s problem

Appendix K of the [manuscript](../paper/Universal_Deformations.pdf#page=215) starts with a question about the six test energies. Differentiation gives six elastic forces. Why do those particular forces suffice to test every admissible energy? The calculation can be repeated here. The argument relating the forces to the geometry of the strain invariants is in §9.

Use this guide to find the corresponding distinction in each branch. The [registry](registry.json) gives the hypotheses, coefficient domains, commands, and expected results. The [input digests](inputs.json) pin the programs and data. The [full record](runs/full/report.json) covers 34 jobs, 50 stages, and 32 groups of inputs. The [mathematical obligations](contracts/analytic-obligations.md) describe the arguments beyond those calculations.

## Read a result or run a calculation

The tables link to the exact scripts and recorded outputs. Numbers in the output column count commands within a job. To repeat the example in K.1, install the [pinned packages](../requirements.txt) with Python 3.12 and run the following from the repository root.

~~~sh
python verification/run.py --list
python verification/run.py --only six-constitutive-laws
~~~

The runner checks the inputs and executes each job on a private copy. New results go to `verification-output/`. For a wider replay use `make verify-smoke` (24 jobs), `make verify-certificates` (33, including the smoke checks), or `make verify-full` (all 34). These groups describe computational cost. A supplementary example can be more expensive to reproduce than a necessary step.

## Mechanics, families, and varying invariants

Read §§3–11 and Appendices A and B. Local coordinate formulas can become singular at a marked particle. Extending the deformation across such a point requires the continuation argument in B.17–B.19.

| Job | Calculation | Output |
|---|---|---|
| [six-constitutive-laws](checks/six-constitutive-laws/check_kinematics.py) | Six force rows in Table 9, the area transformation, and the cancellation in the twist formula. | [1](runs/full/six-constitutive-laws.1.txt) |
| [energy-jet-coefficients](checks/energy-jet-coefficients/check_algebra.py) | Nine energy derivatives in Table 8 and the determinant for the spectral pairs. | [1](runs/full/energy-jet-coefficients.1.txt) |
| [phase-and-projector-identities](checks/phase-and-projector-identities/check_phase.py) | The phase contraction, pressure interpolation, and a cubic factorization. | [1](runs/full/phase-and-projector-identities.1.txt) |
| [family-jacobians](checks/family-jacobians/check_family_jacobians.py) | The six volume factors for the admissible charts in Table 11. | [1](runs/full/family-jacobians.1.txt) |
| [straight-director-twist](checks/straight-director-twist/check_twist_example.py) | An example with straight integral curves and nonzero twist. | [1](runs/full/straight-director-twist.1.txt) |
| [bending-pressure](checks/bending-pressure/check_bend.py) | The pressure gradients for the bending example in §11. | [1](runs/full/bending-pressure.1.txt) |
| [mixed-hessian-and-shear](checks/mixed-hessian-and-shear/check_reconstruction.py) | Shear and mixed Hessian identities also used in D and E. | [1](runs/full/mixed-hessian-and-shear.1.txt) |
| [marked-curve-and-coordinate-models](checks/marked-curve-and-coordinate-models/check_case_tree_models.py) | Oriented volume, the helix and spiral of Figure 15, and a change of coordinates on a fixed leaf. | [1](runs/full/marked-curve-and-coordinate-models.1.txt) |
| [paired-surface-curvature](checks/paired-surface-curvature/verification_checks.py) | Curvature coefficients in the material and spatial developments of a level surface. | [1](runs/full/paired-surface-curvature.1.txt) |

## Constant stretches and the first three twist cases

Appendix C treats a repeated stretch. In the simple spectrum cases of Appendices D–F, a vanishing twist gives a surface on which the two Euclidean geometries can be compared.

| Job | Calculation | Output |
|---|---|---|
| [repeated-stretch-curvature](checks/repeated-stretch-curvature/check_double_stretch.py) | Cartesian curvature and commutator identities used for Proposition C.5. | [1](runs/full/repeated-stretch-curvature.1.txt) |
| [paired-leaf-curvature](checks/paired-leaf-curvature/) | Paired curvature, work, normal variation, Codazzi equations, and controls for the two-twist argument. | [1](runs/full/paired-leaf-curvature.1.txt) [2](runs/full/paired-leaf-curvature.2.txt) [3](runs/full/paired-leaf-curvature.3.txt) [4](runs/full/paired-leaf-curvature.4.txt) [5](runs/full/paired-leaf-curvature.5.txt) [6](runs/full/paired-leaf-curvature.6.txt) |
| [screw-quotient-hessian](checks/screw-quotient-hessian/check_screw_hessian.py) | The equal transverse Hessian eigenvalues of the screw length in the quotient metric. | [1](runs/full/screw-quotient-hessian.1.txt) |
| [orthogonal-net-defects](checks/orthogonal-net-defects/check_cone_transitions.py) | Defects of the nine-coordinate orthogonal net, including the sparse slice. This cone belongs to the net in F. | [1](runs/full/orthogonal-net-defects.1.txt) |

## From the frame to a common motion

Appendix G determines the evolution of seventeen readings. A dependence among their variations must still be transported on the actual deformation. The [notation guide](notation-map.md) identifies the coordinates, directions, and weights.

| Job | Calculation | Output |
|---|---|---|
| [frame-reconstruction](checks/frame-reconstruction/) | The ranks and weighted evolution equations, followed by curvature and Jacobi checks. | [1](runs/full/frame-reconstruction.1.txt) [2](runs/full/frame-reconstruction.2.txt) |
| [zero-bracket-fibre](checks/frame-reconstruction/central.py) | The zero-bracket fiber and derivative exclusions for Theorem G.S1. Finiteness over the brackets alone does not prove the dimension bound. | [1](runs/full/zero-bracket-fibre.1.txt) |
| [kernel-transport](checks/kernel-transport/) | Bracket and scale variations in G. The second calculation concerns commuting rotations and dilations in I. | [1](runs/full/kernel-transport.1.txt) [2](runs/full/kernel-transport.2.txt) |

## Common Killing fields

Appendix H follows the motions in both bodies. The identities on an orbit and the calculations at a cylindrical limit enter different parts of the argument. Returning from that limit to the original chart requires additional estimates.

| Job | Calculation | Output |
|---|---|---|
| [orbit-boundary](checks/orbit-boundary/verify.py) | Normalization, translation limits, and radial speed identities. | [1](runs/full/orbit-boundary.1.txt) |
| [circle-continuation](checks/circle-continuation/verify_circle_continuation.py) | Phase and derivative estimates on a circle. | [1](runs/full/circle-continuation.1.txt) |
| [principal-stream-area](checks/principal-stream-area/) | The stream Jacobian, director transport, and pressure contractions. | [1](runs/full/principal-stream-area.1.txt) [2](runs/full/principal-stream-area.2.txt) |
| [twist-transport](checks/twist-transport/verify.py) | Radial pressure and the two twist equations. | [1](runs/full/twist-transport.1.txt) |
| [cylinder-rigidity](checks/cylinder-rigidity/check_identities.py) | Linearized modes and the inward quadratic at a mixed cylinder. | [1](runs/full/cylinder-rigidity.1.txt) |
| [two-screws-at-infinity](checks/two-screws-at-infinity/check.py) | Pitch corrections, momentum, and axial estimates for two screws. | [1](runs/full/two-screws-at-infinity.1.txt) |

## Common proper homotheties

In Appendix I, a scalar function of latitude can be continued without continuing the whole deformation. The separate estimates at a pole concern an actual lifted chart.

| Job | Calculation | Output |
|---|---|---|
| [paired-squared-norms](checks/paired-squared-norms/check_paired_norm.py) | The scalar solutions, Wronskian, endpoint recurrences, and drift identities in Lemma I.1. | [1](runs/full/paired-squared-norms.1.txt) |
| [quotient-pressure-divergence](checks/quotient-pressure-divergence/check.py) | The coordinate divergence at two differently ordered rational first jets. | [1](runs/full/quotient-pressure-divergence.1.txt) |
| [mixed-homothety](checks/mixed-homothety/check.py) | Radial Poisson and quotient identities for mixed proper homotheties. | [1](runs/full/mixed-homothety.1.txt) |
| [paired-pole-angle](checks/paired-pole-angle/) | Angular transport and pressure calculations for the paired polar analysis. | [1](runs/full/paired-pole-angle.1.txt) [2](runs/full/paired-pole-angle.2.txt) |

## The complex dimension bound

Appendix J uses Theorem G.S1, which gives a finite projection to the **nine bracket readings**. Closed work for two principal projectors remains part of the coframe system. Their six scalar components occur in the equations and in the example in §J.1.6. Section 9 counts a different object, the stored energies used to test a single placement.

The proof of J.S1 has three steps.

1. **Find a cylinder.** On a minimal invariant family, the Heisenberg tangent minors exclude constant states on an oversized component. The stationary classification and the common-center obstruction give cylinder incidence (J.S2).
2. **Exclude containment of a whole line.** At each positive simple spectrum, §J.5.4 produces one point of local affine dimension at most three on each axial line. This step fixes the mixing parameter. The stronger bounds at selected controls in Table 22 and the numerical bounds of 38 and 32 on candidate angles are additional information.
3. **Exclude individual contacts.** In §J.7 the two transverse cuts contain the line. The mixing parameter remains a variable in the local equations. The relative quadratics and J.S5 would force containment. At the collision on the positive-sign divisor, the proof instead fixes the angle and uses the isolated section in §J.6.5.

### Incidence and the seventeen-direction example

| Job and stage | What is checked | Use in the paper | Output |
|---|---|---|---|
| symmetry-boundary, 1 | [symbols.py](checks/symmetry-boundary/symbols.py) checks the generator rows and axial square coefficients. | §J.1.5, Table 21. These identities also supply the benchmark. | [1](runs/full/symmetry-boundary.1.txt) |
| symmetry-boundary, 2–3 | [lie_check.py](checks/symmetry-boundary/lie_check.py) checks Lie algebra identities and a Heisenberg example. [operator_check.py](checks/symmetry-boundary/operator_check.py) compares two constructions of the evolution at two rational states. | Structural identities and independent controls. The sample states alone give no all-spectrum conclusion. | [2](runs/full/symmetry-boundary.2.txt), [3](runs/full/symmetry-boundary.3.txt) |
| symmetry-boundary, 4 | [tangent.py](checks/symmetry-boundary/tangent.py) reconstructs two order-14 Jacobian minors and checks the coefficient signs off and on the geometric progression. | §J.1.9. The tangent bound at every ordered simple positive spectrum enters incidence. The full Jacobian has 56 indexed rows. | [4](runs/full/symmetry-boundary.4.txt) |
| symmetry-boundary, 5 | [replay.py](checks/symmetry-boundary/replay.py) verifies the supplied weight-six square minors modulo 29 for 17 generator directions at spectrum (1/4, 1, 4) and pressure ratio 2. | Supplementary benchmark in §J.1.6. | [5](runs/full/symmetry-boundary.5.txt) |
| reselect-symmetry-minors | The same program with --reselect verifies the square minors and also computes the full rectangular rank. The name is historical. The program emits no new list of pivot rows. | Additional check of §J.1.6 only. | [1](runs/full/reselect-symmetry-minors.1.txt) |
| stationary-cylinder-ray, 1 | [geometry.py](checks/stationary-cylinder-ray/geometry.py) checks adapted flatness, the mixed-null determinant, and all three cylinder families at symbolic stretches. | Stationary geometry in §§J.2.1–J.2.5. The classification uses the argument in the text. | [1](runs/full/stationary-cylinder-ray.1.txt) |
| stationary-cylinder-ray, 2 | [verify.py](checks/stationary-cylinder-ray/verify.py) repeats the geometry check and evaluates ten single-cut certificates and five two-cut controls modulo 101. | §J.2.9 and Table 22. The one-cut controls give normalized dimension one, hence affine dimension two, at the indicated points and on the corresponding open loci. | [2](runs/full/stationary-cylinder-ray.2.txt) |
| moving-curve-center | [verify.py](checks/moving-curve-center/verify.py) checks transport, transition signs, determinant factors, and the center formulas. | §§J.2.7–J.3.5. The proof supplies the complete curve, positivity, the residue argument, and the global section. The pressure forms may have a common zero. | [1](runs/full/moving-curve-center.1.txt) |

### Local dimension at cylinders

| Job and stage | What is checked | Use in the paper | Output |
|---|---|---|---|
| cylinder-angle-relative, 1 | [replay.py](checks/cylinder-angle-relative/replay.py) regenerates the two fixed-mixing constructions and denominator data, compares them with the supplied coefficients, and runs the quartic controls. | §J.5. The chart with A₁ = 1, A₀ = a, and z₄ = 0 supplies the identities used at the good point. The two modular controls in Table 24 give additional local information. | [1](runs/full/cylinder-angle-relative.1.txt) |
| cylinder-angle-relative, 2 | [good_point.py](checks/cylinder-angle-relative/good_point.py) checks the pivot factors, common-root identity, and nonzero limit at infinity. | §J.5.4. At every positive simple spectrum a finite ordinary angle can be chosen on each line. Both stages fix the angle when taking a section. | [2](runs/full/cylinder-angle-relative.2.txt) |
| cylinder-endpoints-E4, 1 | [replay.py](checks/cylinder-endpoints-E4/replay.py) verifies the relative quadratic identities on the ordinary and signed charts, the endpoint choices, and the last gap at h = 2. | J.S5 and §§J.7.2–J.7.4. The moving center matters even where the final quadratic coefficients are evaluated at a single angle. The collision below is treated separately. | [1](runs/full/cylinder-endpoints-E4.1.txt) |
| cylinder-endpoints-E4, 2 | [discovery/check.py](checks/cylinder-endpoints-E4/discovery/check.py) checks the rational simple-root chart, ruler reversal, root counts at controls, and a quartic witness. | Supplementary fixed-angle calculation for E₄. | [2](runs/full/cylinder-endpoints-E4.2.txt) |
| cylinder-collision-E3 | [replay.py](checks/cylinder-collision-E3/replay.py) runs [spectrum.py](checks/cylinder-collision-E3/spectrum.py) and [verify.py](checks/cylinder-collision-E3/verify.py). The full fixed-angle theorem includes the ordinary cover, the failed pivot, and the collision. | J.S4. The final proof uses the shared equations and the collision in §J.6.5. The stronger exclusion on the rest of E₃ is retained. | [1](runs/full/cylinder-collision-E3.1.txt) |
| cylinder-normal-sections | [replay.py](checks/cylinder-normal-sections/replay.py) runs the conic and ruler calculations, ten representatives modulo 7, and three projective line checks modulo 101 at (s,u) = (4,7), (7,4), and (15,29). | Supplementary. The program treats generic and exceptional parameter values on specified lines. Varying the parameter between fixed sections does not prove the joint estimate in J.S5. Table 22 comes from stationary-cylinder-ray, stage 2. | [1](runs/full/cylinder-normal-sections.1.txt) |

At the collision, [pgsquare.json](checks/cylinder-collision-E3/certificates/pgsquare.json) reduces the tangent directions to a plane. The mixed and pure quartics use [pgcert.json](checks/cylinder-collision-E3/certificates/pgcert.json), [pg4_lin.json](checks/cylinder-collision-E3/certificates/pg4_lin.json), and [progression.py](checks/cylinder-collision-E3/progression.py). The five exceptional denominator cases in Table 26 are checked by [pgpoints.py](checks/cylinder-collision-E3/pgpoints.py). The good-reduction argument in the text carries isolation to characteristic zero.

## Conventions and evidence

- The [notation map](notation-map.md) identifies the eight derivative measurements in §G.1.1, distinguishes the 56 indexed Jacobian rows from the 52 cylinder seeds, and gives the indices of all 700 available rows.
- The [kernel-transport](checks/kernel-transport/unified/rank_incidence.py) job first checks the transport identity in 51 channels and the affine and cylindrical controls ([output](runs/full/kernel-transport.1.txt)). Its [second program](checks/kernel-transport/unified/geometry_check.py) checks constant-norm traces, angular pressure, and polar coefficients in the commuting dilation–rotation geometry of Appendix I ([output](runs/full/kernel-transport.2.txt)).
- The registry retains the target strings associated with the shipped receipts. In particular, “reselection” in the benchmark target means the rank cross-check described above. In the normal-section job, varying an angle refers to covering parameter values. Only the relative calculation in cylinder-endpoints-E4 tests displacement from the moving cylinder in J.S5.
- The normal-section program compares freshly normalized output against [stored digests](checks/cylinder-normal-sections/expected.json). The [source hashes](provenance/normal-section-source-digests.json) and [migration recipe](provenance/source-edits.json) document the original logs. Those logs are neither distributed nor needed to replay the check.
- The [crosswalk](provenance/replay-crosswalk.tsv) records historical job keys. L, A, E3, and BOUND are calculation names. The [retired jobs](release/retired-jobs.tsv) do not enter this replay. The extension-field probe in [run.py](run.py) checks the arithmetic environment.
- The [Kafadar finite-jet audit](../supplements/kafadar-finite-jets/README.md) has its own inputs, scripts, and recorded outputs. It is separate from the 34 registered jobs. For the relationship between the paper and Lean, consult the [comparison guide](../supplements/manuscript-lean/Guide.pdf) and [joint audit](../lean-appendix-j/evidence/checks.txt).

From the repository root, run the following to check the shipped tables, source hashes, and receipts. These commands read existing evidence. The [reproduction instructions](../README.md) explain how to run the calculations afresh.

~~~sh
python verification/render_tables.py --check
python verification/check_release.py
python paper/check.py
sha256sum --check --quiet SHA256SUMS
~~~
