# Reading the coefficient files

The opening of Section 3 (p. 12) sets the mechanics conventions for Parts I–IV. For paired positions and vectors, material symbols and coordinate indices are uppercase and spatial ones lowercase. The lowercase principal label $i$ follows the same direction in either body. Part V introduces local notation for each argument. For example, §I.2.1 takes $x$ as the independent variable in $X(x)$, whereas §§G.1 and J.1.1 use $x$ for the bracket array to match the verification files.

| Object in the paper | Representation in verification code | Convention |
|---|---|---|
| Material point **X**, current point **x** | Neither is the array named x | A deformation carries the first point to the second. |
| Material principal director **N**ᵢ, normalized spatial director **n**ᵢ | Frame index 0, 1, 2 | Appendix G numbers the material directors 1, 2, 3. Appendix J numbers the same frame 0, 1, 2. A director need not be a surface normal. |
| Positive squared stretch dᵢ | d[0:3] or normalized spectrum (s,1,u) | Incompressibility gives product one in physical units. A common spectral scaling may be removed in the polynomial charts. Gap coordinates are local to the indicated chart. |
| Measured state (b,q,τ) in G | (x,q,t), 9+6+2 entries, weights 1,2,3 | Bracket-pair order 01, 02, 12, then output frame index. Derivative rows stack by direction. Preserve list order even when individual entries vanish. |
| Projector work in G and J | f0 and f1, two rows of three scalar components | The two closure equations use these covectors. The finite projection in G.S1 uses all nine brackets. The six tests in Section 9 vary the energy on one placement, with a separate pressure for each energy. |
| Principal twists in the unrestricted coframe | U=x[2]=−h₃, V=x[4]=h₂, W=x[6]=−h₁ in the order of G | A pointwise zero is imposed after ambient differentiation. Two zero components of this triple at one state have no open-patch interpretation. |
| Material vectors and orbit lengths | Bold U,V in the foundations, scalar leaf shears in D, squared orbit lengths in H | H's co-moving meridional chart can use lowercase (r,z) for the first ruler. I's local x,X can reverse the ordinary material/current convention. See the chart resets. |
| Stress and potential | Bold P is nominal stress, projector-work potentials are scalar, and P in the eliminations is chart-local | A potential for one projector has a different role from the multiplier of an elastic energy. |
| Strain and curvature readings | Bold B is the current left strain tensor. B in code can be a list of residuals, a matrix, or a local leaf coefficient | Each tested array is defined by the script in its registered coefficient field. |
| Constitutive t, leaf t, orbit t, and the array t | I₂ in the constitutive chart, a leaf label in D/E, a group parameter in H/I, or the pair τ of second derivatives in G | None denotes the time evolution of a material particle. |
| Nine coordinates in F | Six bends and three selected derivatives | The patch-dependent orthogonal-net closure differs from the unrestricted 17-reading compatibility cone V_d. Its dimension is a complex algebraic dimension. |
| Cylinder at a boundary | H uses a realized limiting germ. J uses a point of a complex invariant cone | Complex incidence alone supplies no realized real cylinder. |

The [Kafadar supplement](../supplements/kafadar-finite-jets/Kafadar_finite_jet_audit.pdf) uses the original paper’s connection matrix Γ and its convention for the frame bracket. In the note, indices run from 1 to 3. In the [witness data](../supplements/kafadar-finite-jets/witnesses.json) the corresponding array indices run from 0 to 2. In an ordered second derivative the outer differentiation index comes first.

## The frame measurements in G

In §G.1 the three brackets are taken in the order (1,2), (1,3), (2,3). Each has components numbered 0, 1, 2 along the material directors $e_1,e_2,e_3$. The resulting array is $b=(A_0,A_1,A_2,B_0,B_1,B_2,C_0,C_1,C_2)$. The reconstruction calls this array x. It describes the frame at a particle and carries no position information.

The columns below refer to the derivative arrays $Y$ and $E$ of §G.1.1. For a block of length $n$, entry $ni+j$ is the derivative of component $j$ along $e_{i+1}$. Here $n=9$ for $Y$ and $n=6$ for $E$. These indices are distinct from positions in the complete state.

| Measurement | Material derivative | Derivative array | State index |
|---|---|---|---|
| $q_0$ | $e_2(A_1)$ | Y[10] | 9 |
| $q_1$ | $e_3(A_0)$ | Y[18] | 10 |
| $q_2$ | $e_3(A_1)$ | Y[19] | 11 |
| $q_3$ | $e_3(B_2)$ | Y[23] | 12 |
| $q_4$ | $e_3(C_0)$ | Y[24] | 13 |
| $q_5$ | $e_3(C_2)$ | Y[26] | 14 |
| $\tau_0$ | $e_3(q_0)$ | E[12] | 15 |
| $\tau_1$ | $e_3(q_4)$ | E[16] | 16 |

See the [reconstruction](checks/frame-reconstruction/state.py), [recorded pivots](runs/full/frame-reconstruction.1.txt), [Lean indices](../lean/Ericksen/FrameRows.lean), and [derivative definitions](../lean/Ericksen/FrameEvolution.lean).

### From the material frame to the verification indices

| Quantity | §16 and Appendix G | Appendix J |
|---|---|---|
| Frame and squared stretches | $\mathbf N_{i+1}=e_{i+1}$ and $d_{i+1}$ | $\epsilon_i=e_{i+1}$ and $\widehat d_i=d_{i+1}$ for $i=0,1,2$ |
| Complete state | $S=(b,q,\tau)$ with $x=b$ in the reconstruction | $S=(x,q,t)$ with $t_j=\tau_j$ for $j=0,1$ |
| Directional evolution | $\mathcal D_{i+1}$ in §16, written $D_{i+1}$ in G | $F_i=D_{i+1}$, also written $\widehat D_i$ |
| Scaling | Euler field $\mathcal E$ | $E=\mathcal E S=(x,2q,3t)$ |

In §G.1.1 the ordinary $E$ stacks the three derivatives of $q$. In §G.2, $Y$ switches from the first derivative array to the material generator when the argument returns to the placement. In J the state convention applies to the blocks of $S$. The trace calculation on p. 185 uses a scalar $\tau$. Sections J.5.2 and J.6.2 separately define scalar displacements $x,t$ and a factor variable $t$.

The example in §G.2 carries along the full compatibility system at a fixed ordered frame and spectrum. The two coefficient matrices must be nonsingular there. This preserves the transport kernel. The registered indices, pivots, and individual minors refer to the original measurements throughout. The example adds no certificate or formal lemma.

The three cubic conditions are entries 0, 3, 6 of the eleven complementary equations. They come from rows 6, 15, 20 of the 27 equations for derivatives of $q$. For the next system, $B^{\mathrm{res}}_j$ denotes entry $j$ in the list of 45 residuals. The bracket $B_0$ is a separate quantity. For example, $B^{\mathrm{res}}_{33}$ comes from row 81 of the 99 equations and becomes row 44 in the Heisenberg calculation and row 40 in the cylinder calculation. See the [row selections](../lean/Ericksen/FrameSelections.lean). In §G.1.3 differentiate the full residuals 14 and 22 before restriction. Directions 1 and 2 in the [output](runs/full/zero-bracket-fibre.1.txt) mean $e_2$ and $e_3$.

In Appendix F the suffixes D1, D2, and D3 identify LaTeX labels for (F.1)–(F.3). The [orthogonal-net check](checks/orthogonal-net-defects/check_cone_transitions.py) constructs the expressions directly.

## Reproducing a row number in Appendix J

The [Heisenberg calculation](checks/symmetry-boundary/tangent.py) in §J.1.9 keeps the **56 raw indices**. Rows 0–10 refer to the lower equations. Rows 11–55 refer to the 45 third-lift complementary equations. A Jacobian column corresponds to one of the 17 state coordinates. The raw indices are used for the two minors.

The cylinder calculations in §§J.2.9, J.5, J.6, and J.7 use a **different, zero-based ordering**. In [circuit.json](checks/stationary-cylinder-ray/circuit.json), the lower block has eleven rows. Entries 1, 2, 5, and 9 have empty term lists. Omit just those four. The seven remaining rows include redundant equations. Replacing them by a basis would change the indices. The six distributed copies of the circuit agree byte for byte.

| Cylinder row | Construction |
|---|---|
| 0–6 | The lower rows 0, 3, 4, 6, 7, 8, and 10, in that order. |
| 7–51 | The 45 rows of the complementary operator L, in order. Row 7 here corresponds to raw row 11. |
| 52–57 | Bracket defects on $\tau_0,\tau_1$ in positions 15 and 16 for each of the pairs 01, 02, and 12, in that order. |
| 58–213 | For seed j from 0 through 51, its derivative in direction i = 0, 1, or 2 is row 58 + 3j + i. |
| 214–699 | Differentiate the 162 appended rows. For row k from 52 through 213, the derivative in direction i is row 214 + 3(k − 52) + i. |

The first 52 seeds give 214 rows after appending six defects and 156 derivatives. The next 486 derivatives bring the available pool to 700. A witness can request individual rows from that pool. See the [assembly](checks/stationary-cylinder-ray/attachment.py), [symbolic indexing](checks/cylinder-angle-relative/symbolic.py), and [higher derivative lookup](checks/cylinder-collision-E3/progression.py). All spatial differentiation precedes the cuts.

In §J.5.4 the second fixed-angle construction uses A₁ = 1, A₀ = a, and z₄ = 0. In J.S5 the current coordinate is α = S₀ and the moving displacement is z₉ = S₉ + α. The center stays variable while linear terms are canceled. In §J.6.5 the collision is tested with a fixed center. The [stage index](README.md) identifies which scripts implement these operations.
