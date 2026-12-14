# Source readings for the two studies

The keys follow the printed essays. Each location opens the original file. Line numbers refer to the Lean sources in this repository. The displayed source fragments are locators. Enclosing namespaces, notation, variables, typeclasses, and `include` commands in the linked file remain in force. Start there for the full theorem and proof. The TSV also gives each file’s direct imports. An import alone does not establish use by a theorem.

## A01 · What is classified at a point?

Thm. 10.1, p. 34 · Statement and scope

**Scope.** Both classify the original marked particle, even if a coordinate formula fails there.

**Formal scope.** Lean takes interior regularity as an input for general necessity. It obtains one listed family in fixed frames.

- [`Ericksen.AppendixJ.Integration.finite_classification`](../../lean-appendix-j/integration/PaperClassification.lean#L74) · PaperClassification.lean, line 74 · Theorem 10.1 (p. 34); Theorem 16.1 (p. 50); Theorem J.S1 (p. 175)
  `theorem finite_classification : finiteUniversal e x ↔ finiteListedGerm e x`
- [`Ericksen.Local.listed`](../../lean/Ericksen/Statement.lean#L138) · Statement.lean, line 138 · Statement interface (direct source)
  `def listed (c : Chart) : Prop := ∃ (f : Family) (g h : Motion) (N T : Set V), IsOpen N ∧ c.base.coords ∈ N ∧ N ⊆ c.source ∧ IsConnected N ∧ IsOpen T ∧ IsConnected T ∧ (∀ t ∈ T, f.regular t) ∧ InjOn (fun t => g.act (f.source t)) T ∧ (fun t => g.act (f.source t)) '' T ⊆ N ∧ N ⊆ closure ((fun t => g.act (f.source t)) '' T) ∧ ∀ t ∈ T, (c.place ⟨g.act (f.source t)⟩).coords = h.act (f.current t)`
- [`Ericksen.Variable.finiteUniversal`](../../lean/Ericksen/FiniteSixPressures.lean#L16) · FiniteSixPressures.lean, line 16 · Theorem 9.4 (p. 33)
  `def finiteUniversal (e : PartialHomeomorph V V) (x : V) : Prop := (∀ᶠ y in 𝓝 x,(chartJac e y).det=1) ∧ ∀ (Ω : Set Pair) (W : Pair→ℝ), IsOpen Ω → tracePair (finiteSpatialStrain e (e x))∈Ω → ContDiffOn ℝ 3 W Ω → ∃ p : V→ℝ,pressureBalances (strainElastic (finiteSpatialStrain e) W) p (e x)`
- [`Ericksen.Local.Family.current`](../../lean/Ericksen/Statement.lean#L116) · Statement.lean, line 116 · Statement interface (direct source)
  `def Family.current : Family → V → V | .affine L b _, t => L.mulVec t + b | .planeCylinder α β γ d _, t => cyl (Real.sqrt (2*α*t 0+d)) (β*t 1) (t 2/(α*β)+γ*t 1) | .cylinderPlane α β γ _, t => ![α*(t 0)^2/2, β*t 1, t 2/(α*β)+γ*t 1] | .cylinderCylinder A C k δ a b _, t => cyl (Real.sqrt (A*(t 0)^2+C)) (k*t 1+δ*t 2) (a*t 1+b*t 2) | .sphereSphere Q C _, t => Q.mulVec (spherical ((Q.det*(t 0)^3+C) ^ (1/3 : ℝ)) (t 1) (t 2)) | .logCylinder A M K E R₀ _ _ _, t => cyl (A*t 0) (M*t 1+K*Real.log (t 0/R₀)) (E*t 2)`
- [`Ericksen.Variable.finiteListedGerm`](../../lean/Ericksen/FiniteListedSufficiency.lean#L11) · FiniteListedSufficiency.lean, line 11 · Theorem 10.1 (p. 34)
  `def finiteListedGerm (e : PartialHomeomorph V V) (x : V) : Prop := ∃ c : Chart,c.base.coords=x ∧ placed c=(e : V→V) ∧ inverseCoord c=(e.symm : V→V) ∧ listed c`

## A02 · Two rulers and one work form

Secs. 3–9, pp. 12–31 · Common calculation

**Translation.** Pulling back the spatial work form gives the material pressure equation by the chain rule.

**Formal scope.** Lean proves local pressure recovery. The compressible affine theorem is a separate result.

- [`Ericksen.Local.pulledMetric`](../../lean/Ericksen/Statement.lean#L46) · Statement.lean, line 46 · Statement interface (direct source)
  `def pulledMetric (c : Chart) (X : Material) (v w : V) := dot ((gradient c.place X.coords).mulVec v) ((gradient c.place X.coords).mulVec w)`
- [`Ericksen.Local.spatialB`](../../lean/Ericksen/Statement.lean#L54) · Statement.lean, line 54 · Statement interface (direct source)
  `def spatialB (c : Chart) (y : V) : Mat := let F := gradient c.place (c.inverse ⟨y⟩).coords F * F.transpose`
- [`Ericksen.Local.elastic`](../../lean/Ericksen/Statement.lean#L62) · Statement.lean, line 62 · Statement interface (direct source)
  `def elastic (c : Chart) (W : Pair → ℝ) (y : V) : Mat := let B := spatialB c y let dW := fderiv ℝ W (tracePair B) (2 * dW (basisVector 0)) • B - (2 * dW (basisVector 1)) • B.adjugate`
- [`Ericksen.Local.pressure_pullback`](../../lean/Ericksen/NecessityTests.lean#L14) · NecessityTests.lean, line 14 · Lemma 12.1 (p. 42)
  `theorem pressure_pullback (c : Chart) (T : V → Mat) (p : V → ℝ) (bal : pressureBalances T p (c.place c.base).coords) : near c.source c.base.coords fun x => let χ`
- [`Ericksen.Local.incompressible_iff_closed_work`](../../lean/Ericksen/NecessityTests.lean#L55) · NecessityTests.lean, line 55 · Lemma 9.3 (p. 31)
  `theorem incompressible_iff_closed_work (c : Chart) : incompressible c ↔ isochoric c ∧ ∀ (Ω : Set Pair) (W : Pair → ℝ), IsOpen Ω → tracePair (spatialB c (c.place c.base).coords) ∈ Ω → ContDiffOn ℝ 3 W Ω → ∀ᶠ y in 𝓝 (c.place c.base).coords, ∀ v w : V, fderiv ℝ (elasticWork c W) y v w = fderiv ℝ (elasticWork c W) y w v`
- [`Ericksen.Local.compressibleAffine`](../../lean/Ericksen/Compressible.lean#L322) · Compressible.lean, line 322 · Proposition 9.2 (p. 30); Theorem 10.1 (p. 34)
  `theorem compressibleAffine (c : Chart) (hc : compressible c) : affinePositive c`
- [`Ericksen.Local.affineCompressible`](../../lean/Ericksen/Affine.lean#L37) · Affine.lean, line 37 · Proposition 9.2 (p. 30)
  `theorem affineCompressible (c : Chart) (h : affinePositive c) : compressible c`

## A03 · Why nine laws can be fixed in advance

Lemma 9.3, p. 31 · Change of basis

**Translation.** Centering a test at the particle and eliminating lower derivatives of fixed monomials invert the same triangular matrix.

**Formal scope.** Lean proves the nine-law criterion directly at finite regularity.

- [`Ericksen.Variable.pressure_iff_nine_contraction`](../../lean/Ericksen/FiniteNineCoefficientCriterion.lean#L12) · FiniteNineCoefficientCriterion.lean, line 12 · Lemma 9.3 (p. 31)
  `theorem pressure_iff_nine_contraction {B : V→Mat} {W : Pair→ℝ} {x : V} (b : ∀ᶠ y in 𝓝 x,∀ i j,ContDiffAt ℝ 2 (fun z=>B z i j) y) (w : ∀ᶠ y in 𝓝 x,ContDiffAt ℝ 3 W (tracePair (B y))) : (∃ p,pressureBalances (strainElastic B W) p x) ↔ ∀ᶠ y in 𝓝 x,(∑ i,nineEnergyJet W i (tracePair (B y)) • physicalCurlCoefficients B y i)=0`
- [`Ericksen.Variable.monomial_jets_separate`](../../lean/Ericksen/MonomialJetSeparation.lean#L65) · MonomialJetSeparation.lean, line 65 · Table 8 (p. 31)
  `theorem monomial_jets_separate (q : Pair) (A : Fin 9→V) (zero : ∀ k : Fin 9, (∑ i,nineEnergyJet (invariantMonomial (nineTrialDegrees k).1 (nineTrialDegrees k).2) i q • A i)=0) : ∀ i,A i=0`
- [`Ericksen.Variable.nine_monomials_iff_coefficients`](../../lean/Ericksen/FiniteNineCoefficientCriterion.lean#L25) · FiniteNineCoefficientCriterion.lean, line 25 · Lemma 9.3 (p. 31)
  `theorem nine_monomials_iff_coefficients {B : V→Mat} {x : V} (b : ∀ᶠ y in 𝓝 x,∀ i j,ContDiffAt ℝ 2 (fun z=>B z i j) y) : (∀ k : Fin 9,∃ p,pressureBalances (strainElastic B (invariantMonomial (nineTrialDegrees k).1 (nineTrialDegrees k).2)) p x) ↔ ∀ᶠ y in 𝓝 x,∀ i,physicalCurlCoefficients B y i=0`
- [`Ericksen.Variable.finite_universal_iff_table_eight`](../../lean/Ericksen/FiniteNineCoefficientCriterion.lean#L50) · FiniteNineCoefficientCriterion.lean, line 50 · Lemma 9.3 (p. 31)
  `theorem finite_universal_iff_table_eight (e : PartialHomeomorph V V) {x : V} (hx : x∈e.source) (sf : ContDiffAt ℝ 3 (e : V→V) x) : finiteUniversal e x ↔ (∀ᶠ z in 𝓝 x,(chartJac e z).det=1) ∧ ∀ᶠ y in 𝓝 (e x),∀ i,physicalCurlCoefficients (finiteSpatialStrain e) y i=0`
- [`Ericksen.Variable.finite_universal_iff_nine_monomials`](../../lean/Ericksen/FiniteNineCoefficientCriterion.lean#L71) · FiniteNineCoefficientCriterion.lean, line 71 · Lemma 9.3 (p. 31)
  `theorem finite_universal_iff_nine_monomials (e : PartialHomeomorph V V) {x : V} (hx : x∈e.source) (sf : ContDiffAt ℝ 3 (e : V→V) x) : finiteUniversal e x ↔ (∀ᶠ z in 𝓝 x,(chartJac e z).det=1) ∧ ∀ k : Fin 9,∃ p,pressureBalances (strainElastic (finiteSpatialStrain e) (invariantMonomial (nineTrialDegrees k).1 (nineTrialDegrees k).2)) p (e x)`

## A04 · Six laws and the missing derivative

Theorem 9.4, p. 33 · Different intermediate proof

**Different proof.** At a double root the paper rules out independence on an open set. Lean differentiates the determinant at one point.

**Formal scope.** The same rank bound follows even at a splitting root. The complex cubic step agrees.

- [`Ericksen.Variable.six_pressure_invariant_rank`](../../lean/Ericksen/SixPressureInvariantRank.lean#L19) · SixPressureInvariantRank.lean, line 19 · Theorem 9.4 (p. 33)
  `theorem six_pressure_invariant_rank {c:Chart} (iso:isochoric c) {p:Fin 6→V→ℝ} (bal:∀ i,pressureBalances (elastic c (sixTrialEnergy i)) (p i) (placed c c.base.coords)) : let z:=placed c c.base.coords;let I`
- [`Ericksen.Variable.six_pressures_principal_equations`](../../lean/Ericksen/SixPressurePrincipalNormal.lean#L13) · SixPressurePrincipalNormal.lean, line 13 · Theorem 9.4 (p. 33)
  `theorem six_pressures_principal_equations {c:Chart} {z:V} (hz:z∈c.target) {Q:Mat} {d:V} (orth:Q.transpose*Q=1) (diag:BlockStress.conjugate Q (spatialB c z)=Matrix.diagonal d) (volume:(spatialB c z).det=1) {p:Fin 6→V→ℝ} (bal:∀ i,pressureBalances (elastic c (sixTrialEnergy i)) (p i) z) : let S:=Q.mulVec (invariantGradient (fun y=>tracePair (spatialB c y) 0) z) let T:=Q.mulVec (invariantGradient (fun y=>tracePair (spatialB c y) 1) z) ∀ i j:Fin 3,((d j:ℂ)-d i)*(1+Complex.I/((d i:ℂ)*d j))*complexReading S T i*complexReading S T j=0`
- [`Ericksen.Variable.sixTrialEnergy`](../../lean/Ericksen/SixConstitutiveGerms.lean#L12) · SixConstitutiveGerms.lean, line 12 · Theorem 9.4 (p. 33)
  `def sixTrialEnergy (i:Fin 6) (q:Pair) : ℝ := let s:=q 0;let t:=q 1 (![s,t,(s^2-t^2)/2,s*t,(s^3-3*s*t^2)/6,(3*s^2*t-t^3)/6]:Fin 6→ℝ) i`
- [`Ericksen.Variable.physical_centered_cubic_rows`](../../lean/Ericksen/PhysicalCubicForceRows.lean#L38) · PhysicalCubicForceRows.lean, line 38 · Theorem 9.4 (p. 33)
  `theorem physical_centered_cubic_rows {c:Chart} {z:V} (hz:z∈c.target) {p:Fin 6→V→ℝ} (bal:∀ i,pressureBalances (elastic c (sixTrialEnergy i)) (p i) z) : let B:=spatialB c z;let s:=invariantGradient (fun y=>tracePair (spatialB c y) 0) z let t:=invariantGradient (fun y=>tracePair (spatialB c y) 1) z (cubicForceRow s t B B.adjugate).transpose=cubicForceRow s t B B.adjugate ∧ (cubicForceRow s t (-B.adjugate) B).transpose=cubicForceRow s t (-B.adjugate) B`
- [`Ericksen.Variable.six_pressures_common_principal_space`](../../lean/Ericksen/SixPressurePrincipalNormal.lean#L38) · SixPressurePrincipalNormal.lean, line 38 · Theorem 9.4 (p. 33)
  `theorem six_pressures_common_principal_space {c:Chart} {z:V} (hz:z∈c.target) (volume:(spatialB c z).det=1) {p:Fin 6→V→ℝ} (bal:∀ i,pressureBalances (elastic c (sixTrialEnergy i)) (p i) z) : let B:=spatialB c z;let G`

## A05 · Recovering a normal force from two tests

Sec. 9.5, pp. 32–33 · Same obstruction

**Scope.** The regular-level argument agrees. The two routes use different regularity when passing from the six tests to arbitrary energies.

**Formal scope.** Lean proves the smooth criterion directly. Its general finite route uses the interior principle.

- [`Ericksen.Variable.incompressible_iff_six_trial_pressures`](../../lean/Ericksen/SixConstitutiveCriterion.lean#L43) · SixConstitutiveCriterion.lean, line 43 · Theorem 9.4 (p. 33)
  `theorem incompressible_iff_six_trial_pressures (c : Chart) : incompressible c ↔ isochoric c ∧ ∀ i : Fin 6, ∃ p : V → ℝ, pressureBalances (elastic c (sixTrialEnergy i)) p (placed c c.base.coords)`
- [`Ericksen.Variable.finite_six_criterion_of_interior`](../../lean/Ericksen/FiniteSixPressures.lean#L53) · FiniteSixPressures.lean, line 53 · Theorem 9.4 (p. 33)
  `theorem finite_six_criterion_of_interior (interior : mixedInteriorRegularity) (e : PartialHomeomorph V V) {x : V} (hx : x∈e.source) (sf : ContDiffAt ℝ 3 (e : V→V) x) : finiteUniversal e x ↔ finiteSixPressures e x`
- [`Ericksen.Variable.six_test_force_channels`](../../lean/Ericksen/SixTestForceChannels.lean#L20) · SixTestForceChannels.lean, line 20 · Equation (9.2) (p. 31)
  `theorem six_test_force_channels {c:Chart} {o:V} {r:ℝ} (ball:regularSixTestBall c o r) : let I`
- [`Ericksen.Variable.six_pressures_close_arbitrary_work`](../../lean/Ericksen/SixConstitutiveCriterion.lean#L12) · SixConstitutiveCriterion.lean, line 12 · Theorem 9.4 (p. 33)
  `theorem six_pressures_close_arbitrary_work {c : Chart} {U : Set V} (op : IsOpen U) (target : U ⊆ c.target) (vol : ∀ y ∈ U, (spatialB c y).det = 1) {p : Fin 6 → V → ℝ} (bal : ∀ y ∈ U, ∀ i, pressureBalances (elastic c (sixTrialEnergy i)) (p i) y) (W : Pair → ℝ) (sw : ∀ y ∈ U, ContDiffAt ℝ 3 W (tracePair (spatialB c y))) {x : V} (hx : x ∈ U) (v w : V) : fderiv ℝ (elasticWork c W) x v w = fderiv ℝ (elasticWork c W) x w v`

## A06 · Where the classical theorem enters

Lemma B.18, p. 78 · Conditional input

**Scope.** The paper invokes analytic regularity. Lean states the precise part it needs as a hypothesis.

**Formal scope.** Lean checks the system, estimates, and symbol conditions. The interior theorem remains external.

- [`Ericksen.Variable.analyticConstraintInterior`](../../lean/Ericksen/ProperEllipticInterior.lean#L16) · ProperEllipticInterior.lean, line 16 · Lemma B.18 (p. 78)
  `def analyticConstraintInterior : Prop := ∀ (D : (Fin 3→V)→ℝ) (d : ℝ) (F : V→V) (P : V→ℝ) (x : V) (r C c : ℝ), (∀ J,AnalyticAt ℝ D J) → 0<r → 0≤C → 0<c → ContDiffOn ℝ 2 F (Metric.ball x r) → ContDiffOn ℝ 1 P (Metric.ball x r) → (∀ y∈Metric.ball x r,∀ z∈Metric.ball x r, ‖fderiv ℝ (fderiv ℝ F) y-fderiv ℝ (fderiv ℝ F) z‖≤C*dist y z^(1/2:ℝ) ∧ ‖fderiv ℝ P y-fderiv ℝ P z‖≤C*dist y z^(1/2:ℝ)) → (∀ y∈Metric.ball x r, constraintResidual D d (chartJac F y) (placementLaplacian F y) (fun j=>partialD j P y)=(0,0) ∧ (∀ ξ : V,c*(dot ξ ξ)^3≤(mixedSymbol (dot ξ ξ) ((constraintGradient D (chartJac F y)).mulVec ξ)).det) ∧ ∀ a b : V,b≠0 → (∀ k : ℝ,a≠k • b) → let A:=constraintGradient D (chartJac F y) let L:=mixedSymbol (normPencil a b) (covectorPencil (A.mulVec a) (A.mulVec b)) (L.det.roots.filter (fun z=>0<z.im)).card=3 ∧ (L.det.roots.filter (fun z=>z.im<0)).card=3) → AnalyticAt ℝ F x`
- [`Ericksen.Variable.mixed_of_analytic_constraint_interior`](../../lean/Ericksen/ProperEllipticInterior.lean#L35) · ProperEllipticInterior.lean, line 35 · Lemma B.18 (p. 78)
  `theorem mixed_of_analytic_constraint_interior (interior : analyticConstraintInterior) : mixedInteriorRegularity`
- [`Ericksen.AppendixJ.Integration.fixed_classification`](../../lean-appendix-j/integration/PaperClassification.lean#L26) · PaperClassification.lean, line 26 · Theorem 10.1 (p. 34); §12 (p. 41); Theorem 16.1 (p. 50)
  `theorem fixed_classification (c : Chart) (fixed : ¬tracePairVariesAt c) : incompressible c ↔ listed c`
- [`Ericksen.Variable.finite_first_pressure`](../../lean/Ericksen/FiniteSixPressures.lean#L29) · FiniteSixPressures.lean, line 29 · Theorem 9.4 (p. 33)
  `theorem finite_first_pressure {e : PartialHomeomorph V V} {x : V} (hx : x∈e.source) (sf : ContDiffAt ℝ 3 (e : V→V) x) (tests : finiteSixPressures e x) : ∃ p : V→ℝ,pressureBalances (finiteSpatialStrain e) p (e x)`
- [`Ericksen.AppendixJ.Integration.analytic_germ_classification`](../../lean-appendix-j/integration/PaperClassification.lean#L55) · PaperClassification.lean, line 55 · Theorem 10.1 (p. 34); §11 (p. 37); §12 (p. 41)
  `theorem analytic_germ_classification {e : PartialHomeomorph V V} {x : V} (hx : x ∈ e.source) (an : AnalyticAt ℝ (e : V → V) x) : finiteUniversal e x ↔ finiteListedGerm e x`
- [`Ericksen.AppendixJ.Integration.six_classification`](../../lean-appendix-j/integration/PaperClassification.lean#L79) · PaperClassification.lean, line 79 · Theorem 9.4 (p. 33); Theorem 10.1 (p. 34)
  `theorem six_classification : finiteSixPressures e x ↔ finiteListedGerm e x`

## A07 · What can be read from an immersed leaf?

Apps. A–B, pp. 65–70 · Geometric infrastructure

**Translation.** Normal and tangent projections of Cartesian second derivatives give the two surface equations used in the paper.

**Formal scope.** Lean obtains the needed symmetries for actual developments. No general immersion theorem is required.

- [`Ericksen.Variable.both_measured_shapes`](../../lean/Ericksen/MeasuredVariableShapes.lean#L10) · MeasuredVariableShapes.lean, line 10 · Lemma B.10 (p. 73)
  `theorem both_measured_shapes {X Y : V→V} {G A D : V→ℝ} {z : V} (sx : ContDiffAt ℝ 2 X z) (sy : ContDiffAt ℝ 2 Y z) (sg : DifferentiableAt ℝ G z) (sa : DifferentiableAt ℝ A z) (sd : DifferentiableAt ℝ D z) (pg : 0<G z) (pu : 0<z 2) (cx : adaptedLeafGram X G A D (fun _=>1) (fun _=>1) z) (cy : adaptedLeafGram Y G A D (fun u=>u^2) (fun u=>u⁻¹) z) : let u:=z 2;let g:=G z;let q:=pd 0 A z;let α:=pd 1 A z let τ:=(α+pd 0 D z-2*D z*pd 0 G z/g)/2 let ℓ:=pd 1 D z/g-pd 2 G z+A z*pd 0 G z-D z*pd 1 G z/g^2 let B:=adaptedBending X z g (A z) (D z) g let H:=adaptedBending Y z g (A z) (D z) (Real.sqrt u*g) B 0 0=q*g ∧ B 0 1=g*τ ∧ B 1 1=g^2*ℓ ∧ H 0 0=u^2*(Real.sqrt u*g*(q-u⁻¹)) ∧ H 0 1=u*(g/Real.sqrt u)*(τ/u+(u^3-1)/(2*u)*α) ∧ H 1 1=(g/Real.sqrt u)^2*(Real.sqrt u*(ℓ+g/(2*u)))`
- [`Ericksen.Variable.physical_surface_forms`](../../lean/Ericksen/PhysicalSurfaceRows.lean#L22) · PhysicalSurfaceRows.lean, line 22 · Lemma B.11 (p. 73)
  `theorem physical_surface_forms {X Y : V → V} {G A D : V → ℝ} {z : V} {q : ℝ → ℝ} (sx : ContDiffAt ℝ 2 X z) (sy : ContDiffAt ℝ 2 Y z) (sg : ContDiffAt ℝ 1 G z) (sa : ContDiffAt ℝ 1 A z) (sd : ContDiffAt ℝ 1 D z) (pu : 0<z 2) (pg : 0<G z) (cx : adaptedLeafGram X G A D (fun _=>1) (fun _=>1) z) (cy : adaptedLeafGram Y G A D (fun s=>s^2) (fun s=>s⁻¹) z) (vol : ∀ᶠ y in 𝓝 z,(jac X y).det=1 ∧ (jac Y y).det=1 ∧ pd 0 A y=q (y 2)) : let u:=z 2;let r:=Real.sqrt u let τ:=directorShear G A D;let ℓ:=directorBend G A D scaledLeafForms X (coordinateLevelNormal X G 1) G (fun y=>q u*G y) τ ℓ 1 1 z ∧ scaledLeafForms Y (coordinateLevelNormal Y G (u*r⁻¹)) G (fun y=>r*G y*(q u-u⁻¹)) (fun y=>τ y/u+(u^3-1)/(2*u)*pd 1 A y) (fun y=>r*(ℓ y+G y/(2*u))) u r⁻¹ z`
- [`Ericksen.Variable.simple_normal_physical_symmetries`](../../lean/Ericksen/PhysicalSimpleNormalSymmetries.lean#L17) · PhysicalSimpleNormalSymmetries.lean, line 17 · Lemma B.3 (p. 69)
  `theorem simple_normal_physical_symmetries {c : Chart} {u : V → ℝ} {d : Fin 3 → ℝ → ℝ} {P : Fin 3 → V → Mat} {p q : ℝ → ℝ} {z : V} (patch : simpleNormalSpectralBalance u d P p q z) (physical : spectralInverseRuler c u d P z) (multiplicity : (∀ᶠ x in 𝓝 z, Function.Injective (fun i => d i (u x))) ∨ (∀ᶠ x in 𝓝 z, d 1 (u x) = d 2 (u x))) : let n := increasingLevelNormal u (∃ N : V, dot N N = 1 ∧ (∀ᶠ x in 𝓝 z, n x = N) ∧ inverseRulerAction c z (fun φ => φ.Q = 1 ∧ dot N φ.offset = 0)) ∨ (∃ (C : V) (ρ : ℝ → ℝ), (∀ᶠ x in 𝓝 z, ρ (u x) ≠ 0 ∧ x = C + ρ (u x) • n x) ∧ (∀ᶠ x in 𝓝 z, d 1 (u x) = d 2 (u x)) ∧ inverseRulerAction c z (fun φ => φ.act C = C)) ∨ (∃ (Z C : V) (ρ : ℝ → ℝ), dot Z Z = 1 ∧ (∀ᶠ x in 𝓝 z, ρ (u x) ≠ 0 ∧ dot Z (n x) = 0 ∧ ∃ t : ℝ, x = C + t • Z + ρ (u x) • n x) ∧ inverseRulerAction c z (fun φ => preservesCylinderColumns φ Z C))`
- [`Ericksen.Variable.simple_normal_physical_orbit_models`](../../lean/Ericksen/SimpleNormalOrbitClassification.lean#L42) · SimpleNormalOrbitClassification.lean, line 42 · Proposition B.5 (p. 70)
  `theorem simple_normal_physical_orbit_models {c : Chart} {u : V→ℝ} {d : Fin 3→ℝ→ℝ} {P : Fin 3→V→Mat} {p q : ℝ→ℝ} (iso : isochoric c) (patch : simpleNormalSpectralBalance u d P p q (placed c c.base.coords)) (phy : spectralInverseRuler c u d P (placed c c.base.coords)) (mult : (∀ᶠ y in 𝓝 (placed c c.base.coords),Function.Injective (fun i=>d i (u y))) ∨ (∀ᶠ y in 𝓝 (placed c c.base.coords),d 1 (u y)=d 2 (u y))) : (∃ (Q : Mat) (K : ℝ) (orth : Q.transpose*Q=1),listedFamily c (.sphereSphere Q K orth)) ∨ basedOrbitModels c`

## A08 · How an orbit gives a classical formula

Prop. B.5, pp. 70, 77 · Integration

**Same argument.** Both proofs compare orbit volumes after using orthogonality to remove transverse drift.

**Formal scope.** Lean recovers the classical rows on a regular patch. Return to the original particle is a separate step.

- [`Ericksen.Variable.spectral_tangent_orbit_models`](../../lean/Ericksen/SimpleNormalOrbitClassification.lean#L19) · SimpleNormalOrbitClassification.lean, line 19 · Proposition B.5 (p. 70)
  `theorem spectral_tangent_orbit_models {c : Chart} {u : V→ℝ} {d : Fin 3→ℝ→ℝ} {P : Fin 3→V→Mat} {p q : ℝ→ℝ} {G : Motion→Prop} {A B : KillingData} (iso : isochoric c) (patch : simpleNormalSpectralBalance u d P p q (placed c c.base.coords)) (phy : spectralInverseRuler c u d P (placed c c.base.coords)) (action : inverseRulerAction c (placed c c.base.coords) G) (ab : A.commutator B=0) (ind : crossProduct (A.field (placed c c.base.coords)) (B.field (placed c c.base.coords))≠0) (one : ∀ t,G (flowMotion A.generator t)) (two : ∀ t,G (flowMotion B.generator t)) (tan : ∀ᶠ y in 𝓝 (placed c c.base.coords),∃ s : ℝ, crossProduct (A.field y) (B.field y)=s • increasingLevelNormal u y ∧ dot (A.field y) (increasingLevelNormal u y)=0 ∧ dot (B.field y) (increasingLevelNormal u y)=0) : basedOrbitModels c`
- [`Ericksen.Variable.simple_normal_physical_orbit_models`](../../lean/Ericksen/SimpleNormalOrbitClassification.lean#L42) · SimpleNormalOrbitClassification.lean, line 42 · Proposition B.5 (p. 70)
  `theorem simple_normal_physical_orbit_models {c : Chart} {u : V→ℝ} {d : Fin 3→ℝ→ℝ} {P : Fin 3→V→Mat} {p q : ℝ→ℝ} (iso : isochoric c) (patch : simpleNormalSpectralBalance u d P p q (placed c c.base.coords)) (phy : spectralInverseRuler c u d P (placed c c.base.coords)) (mult : (∀ᶠ y in 𝓝 (placed c c.base.coords),Function.Injective (fun i=>d i (u y))) ∨ (∀ᶠ y in 𝓝 (placed c c.base.coords),d 1 (u y)=d 2 (u y))) : (∃ (Q : Mat) (K : ℝ) (orth : Q.transpose*Q=1),listedFamily c (.sphereSphere Q K orth)) ∨ basedOrbitModels c`
- [`Ericksen.Variable.regular_variable_physical_return`](../../lean/Ericksen/RegularSimpleNormalClassification.lean#L61) · RegularSimpleNormalClassification.lean, line 61 · Proposition B.5 (p. 70); Proposition 11.2 (p. 40)
  `theorem regular_variable_physical_return {c : Chart} (iso : isochoric c) (data : regularVariableSpectralPatch c) : (∃ f : Family,regularVariableFamily f ∧ listedFamily c f) ∧ incompressible c`
- [`Ericksen.Local.Family.current`](../../lean/Ericksen/Statement.lean#L116) · Statement.lean, line 116 · Statement interface (direct source)
  `def Family.current : Family → V → V | .affine L b _, t => L.mulVec t + b | .planeCylinder α β γ d _, t => cyl (Real.sqrt (2*α*t 0+d)) (β*t 1) (t 2/(α*β)+γ*t 1) | .cylinderPlane α β γ _, t => ![α*(t 0)^2/2, β*t 1, t 2/(α*β)+γ*t 1] | .cylinderCylinder A C k δ a b _, t => cyl (Real.sqrt (A*(t 0)^2+C)) (k*t 1+δ*t 2) (a*t 1+b*t 2) | .sphereSphere Q C _, t => Q.mulVec (spherical ((Q.det*(t 0)^3+C) ^ (1/3 : ℝ)) (t 1) (t 2)) | .logCylinder A M K E R₀ _ _ _, t => cyl (A*t 0) (M*t 1+K*Real.log (t 0/R₀)) (E*t 2)`

## A09 · Two commuting fields or two primitives?

B.7–B.10, pp. 71–73 · Equivalent construction

**Translation.** The paper follows two commuting flows. Lean integrates their dual forms and inverts the resulting coordinates.

**Formal scope.** The same tangent columns and unit Jacobian follow. The leaf origins remain free.

- [`Ericksen.Variable.physical_director_coordinates`](../../lean/Ericksen/PhysicalDirectorCoordinates.lean#L27) · PhysicalDirectorCoordinates.lean, line 27 · Lemma B.7 (p. 71)
  `theorem physical_director_coordinates {u : V → ℝ} {m : V → V} {z : V} {q : ℝ → ℝ} (su : ContDiffAt ℝ ∞ u z) (sm : ContDiffAt ℝ ∞ m z) (regular : invariantGradient u z≠0) (law : ∀ᶠ y in 𝓝 z,dot (m y) (m y)=1 ∧ dot (m y) (invariantGradient u y)=0 ∧ (jac m y).trace=0 ∧ fderiv ℝ m y (m y)=q (u y) • invariantGradient u y) : let b : V:=![0,0,u z] ∃ X : PartialHomeomorph V V,b∈X.source ∧ X b=z ∧ ContDiffAt ℝ ∞ X b ∧ ContDiffAt ℝ ∞ X.symm z ∧ ∀ᶠ t in 𝓝 b,u (X t)=t 2 ∧ pd 0 X t=m (X t) ∧ pd 1 X t=crossProduct (invariantGradient u (X t)) (m (X t)) ∧ (jac X t).det=1`
- [`Ericksen.Variable.both_measured_shapes`](../../lean/Ericksen/MeasuredVariableShapes.lean#L10) · MeasuredVariableShapes.lean, line 10 · Lemma B.10 (p. 73)
  `theorem both_measured_shapes {X Y : V→V} {G A D : V→ℝ} {z : V} (sx : ContDiffAt ℝ 2 X z) (sy : ContDiffAt ℝ 2 Y z) (sg : DifferentiableAt ℝ G z) (sa : DifferentiableAt ℝ A z) (sd : DifferentiableAt ℝ D z) (pg : 0<G z) (pu : 0<z 2) (cx : adaptedLeafGram X G A D (fun _=>1) (fun _=>1) z) (cy : adaptedLeafGram Y G A D (fun u=>u^2) (fun u=>u⁻¹) z) : let u:=z 2;let g:=G z;let q:=pd 0 A z;let α:=pd 1 A z let τ:=(α+pd 0 D z-2*D z*pd 0 G z/g)/2 let ℓ:=pd 1 D z/g-pd 2 G z+A z*pd 0 G z-D z*pd 1 G z/g^2 let B:=adaptedBending X z g (A z) (D z) g let H:=adaptedBending Y z g (A z) (D z) (Real.sqrt u*g) B 0 0=q*g ∧ B 0 1=g*τ ∧ B 1 1=g^2*ℓ ∧ H 0 0=u^2*(Real.sqrt u*g*(q-u⁻¹)) ∧ H 0 1=u*(g/Real.sqrt u)*(τ/u+(u^3-1)/(2*u)*α) ∧ H 1 1=(g/Real.sqrt u)^2*(Real.sqrt u*(ℓ+g/(2*u)))`
- [`Ericksen.Variable.physical_surface_forms`](../../lean/Ericksen/PhysicalSurfaceRows.lean#L22) · PhysicalSurfaceRows.lean, line 22 · Lemma B.11 (p. 73)
  `theorem physical_surface_forms {X Y : V → V} {G A D : V → ℝ} {z : V} {q : ℝ → ℝ} (sx : ContDiffAt ℝ 2 X z) (sy : ContDiffAt ℝ 2 Y z) (sg : ContDiffAt ℝ 1 G z) (sa : ContDiffAt ℝ 1 A z) (sd : ContDiffAt ℝ 1 D z) (pu : 0<z 2) (pg : 0<G z) (cx : adaptedLeafGram X G A D (fun _=>1) (fun _=>1) z) (cy : adaptedLeafGram Y G A D (fun s=>s^2) (fun s=>s⁻¹) z) (vol : ∀ᶠ y in 𝓝 z,(jac X y).det=1 ∧ (jac Y y).det=1 ∧ pd 0 A y=q (y 2)) : let u:=z 2;let r:=Real.sqrt u let τ:=directorShear G A D;let ℓ:=directorBend G A D scaledLeafForms X (coordinateLevelNormal X G 1) G (fun y=>q u*G y) τ ℓ 1 1 z ∧ scaledLeafForms Y (coordinateLevelNormal Y G (u*r⁻¹)) G (fun y=>r*G y*(q u-u⁻¹)) (fun y=>τ y/u+(u^3-1)/(2*u)*pd 1 A y) (fun y=>r*(ℓ y+G y/(2*u))) u r⁻¹ z`

## A10 · Why a repeated normal cannot persist

B.13–B.16, pp. 74–76 · Same obstruction

**Translation.** The paper compares radial powers. Lean reads those restrictions from the Gram matrix of the two orbit velocities.

**Formal scope.** The formal contradiction excludes a regular repeated normal, without choosing a global cylinder parametrization.

- [`Ericksen.Variable.paired_leaf_affine_obstruction`](../../lean/Ericksen/PairedLeafElimination.lean#L53) · PairedLeafElimination.lean, line 53 · Lemma B.13 (p. 74)
  `theorem paired_leaf_affine_obstruction {U T : Set ℝ} (ou : IsOpen U) (cu : IsPreconnected U) (ot : IsOpen T) (ct : IsPreconnected T) {u q : ℝ} (pu : 0<u) (one : u^3-1≠0) {g a b h : ℝ→ℝ→ℝ} (eqs : pairedLeafEquations U T u q g a b h) {s t : ℝ} (hs : s∈U) (ht : t∈T) : leafXi g s t=0 ∧ leafEta a s t=0`
- [`Ericksen.Variable.paired_leaf_shape`](../../lean/Ericksen/PairedLeafRigidity.lean#L53) · PairedLeafRigidity.lean, line 53 · Proposition B.15 (p. 75)
  `theorem paired_leaf_shape {U T : Set ℝ} (ou : IsOpen U) (cu : IsPreconnected U) (ot : IsOpen T) (ct : IsPreconnected T) {u q : ℝ} (pu : 0<u) (one : u^3-1≠0) {g a b h : ℝ→ℝ→ℝ} (eqs : pairedLeafEquations U T u q g a b h) {s t : ℝ} (hs : s∈U) (ht : t∈T) : q*g s t*h s t=b s t^2 ∧ (q*g s t≠0 ∨ h s t<0) ∧ ∀ v∈U,∀ w∈T,b v w=b s t ∧ h v w=h s t`
- [`Ericksen.Variable.physical_cylinder_director_profiles`](../../lean/Ericksen/PhysicalCylinderProfiles.lean#L26) · PhysicalCylinderProfiles.lean, line 26 · Proposition B.15 (p. 75)
  `theorem physical_cylinder_director_profiles {c : Chart} {u : V → ℝ} {m : V → V} {p : ℝ → ℝ} {z : V} (patch : repeatedDirectorPatch c u m p z) : ∃ (Z C : V) (a ωr ρ : ℝ → ℝ),dot Z Z=1 ∧ ∀ᶠ x in 𝓝 z, let N:=increasingLevelNormal u x ρ (u x)≠0 ∧ dot Z N=0 ∧ dot N N=1 ∧ (∃ t : ℝ,x=C+t • Z+ρ (u x) • N) ∧ m x=a (u x) • Z+ωr (u x) • crossProduct Z (x-C)`
- [`Ericksen.Variable.physical_repeated_normal_exclusion`](../../lean/Ericksen/RepeatedNormalExclusion.lean#L23) · RepeatedNormalExclusion.lean, line 23 · Proposition B.16 (p. 76)
  `theorem physical_repeated_normal_exclusion {c : Chart} {u : V → ℝ} {m : V → V} {p : ℝ → ℝ} {z : V} (patch : repeatedDirectorPatch c u m p z) : False`

## A11 · Why one regular patch can be enough

B.17–B.19, pp. 77–78 · Return to the mark

**Same argument.** Both continue one fixed formula and test its apparent singularities in Cartesian coordinates.

**Formal scope.** The return holds on an analytic ball. It leaves open how analyticity was obtained.

- [`Ericksen.Variable.classical_ball_return`](../../lean/Ericksen/ClassicalBallReturn.lean#L14) · ClassicalBallReturn.lean, line 14 · Theorem B.17 (p. 77)
  `theorem classical_ball_return {c:Chart} (iso:isochoric c) {r:ℝ} (pr:0<r) (sub:Metric.ball c.base.coords r⊆c.source) (an:AnalyticOnNhd ℝ (placed c) (Metric.ball c.base.coords r)) {f:Family} (allowed:regularVariableFamily f) (g h:Motion) {v:V} (reg:f.regular v) (sv:g.act (f.source v)∈Metric.ball c.base.coords r) (seed:∀ᶠ t in 𝓝 v,placed c (g.act (f.source t))=h.act (f.current t)) : ∃ k:Family,regularVariableFamily k ∧ listedFamily c k`
- [`Ericksen.Variable.variable_subpatch_based_classification`](../../lean/Ericksen/ClassicalBallReturn.lean#L38) · ClassicalBallReturn.lean, line 38 · Corollary B.19 (p. 78)
  `theorem variable_subpatch_based_classification {c:Chart} {r:ℝ} (pr:0<r) (sub:Metric.ball c.base.coords r⊆c.source) (an:AnalyticOnNhd ℝ (placed c) (Metric.ball c.base.coords r)) (volume:∀ x∈Metric.ball c.base.coords r,jacobian c ⟨x⟩=1) {x:V} (mem:x∈Metric.ball c.base.coords r) (patch:regularVariableSpectralPatch (c.rebase x (sub mem))) : ∃ f:Family,regularVariableFamily f ∧ listedFamily c f`
- [`Ericksen.Variable.critical_variable_return`](../../lean/Ericksen/CriticalVariableAssembly.lean#L26) · CriticalVariableAssembly.lean, line 26 · Corollary B.19 (p. 78)
  `theorem critical_variable_return {c:Chart} (inc:incompressible c) (interior:mixedInteriorRegularity) (patches:∀ r:ℝ,0<r → ∃ (x:V) (hx:x∈c.source),x∈Metric.ball c.base.coords r ∧ regularVariableSpectralPatch (c.rebase x hx)) : ∃ f:Family,regularVariableFamily f ∧ listedFamily c f`
- [`Ericksen.Variable.six_tests_connected_variable_classification`](../../lean/Ericksen/VariableBranchClassification.lean#L12) · VariableBranchClassification.lean, line 12 · Corollary B.19 (p. 78)
  `theorem six_tests_connected_variable_classification {c : Chart} (iso : isochoric c) (tests : ∀ i : Fin 6,∃ p : V→ℝ,pressureBalances (elastic c (sixTrialEnergy i)) p (placed c c.base.coords)) {U : Set V} (op : IsOpen U) (conn : IsPreconnected U) (base : c.base.coords∈U) (sub : U⊆c.source) (an : AnalyticOnNhd ℝ (placed c) U) {a b : V} (ha : a∈U) (hb : b∈U) (diff : tracePair (spatialB c (placed c a))≠tracePair (spatialB c (placed c b))) : ∃ f : Family,regularVariableFamily f ∧ listedFamily c f`
- [`Ericksen.Variable.connected_variable_classification_of_interior`](../../lean/Ericksen/VariableBranchClassification.lean#L33) · VariableBranchClassification.lean, line 33 · Corollary B.19 (p. 78)
  `theorem connected_variable_classification_of_interior (interior : mixedInteriorRegularity) {c : Chart} (iso : isochoric c) (tests : ∀ i : Fin 6,∃ p : V→ℝ,pressureBalances (elastic c (sixTrialEnergy i)) p (placed c c.base.coords)) {U : Set V} (op : IsOpen U) (conn : IsPreconnected U) (base : c.base.coords∈U) (sub : U⊆c.source) (localNeo : ∀ x (hx : x∈U),isochoric (c.rebase x (sub hx)) ∧ ∃ p : V→ℝ,pressureBalances (spatialB c) p (placed c x)) {a b : V} (ha : a∈U) (hb : b∈U) (diff : tracePair (spatialB c (placed c a))≠tracePair (spatialB c (placed c b))) : ∃ f : Family,regularVariableFamily f ∧ listedFamily c f`

## A12 · A parallel line in the correct plane

App. C, pp. 80–83 · Geometric reconstruction

**Translation.** A fixed direction in the repeated plane becomes a constant vector killed by the simple spectral projector.

**Formal scope.** Lean supplies the required plane membership as well as parallelism on the germ.

- [`Ericksen.Repeated.physical_paired_double_spacing`](../../lean/Ericksen/PhysicalClockSpacing.lean#L85) · PhysicalClockSpacing.lean, line 85 · Lemma C.1 (p. 80); Lemma C.2 (p. 82)
  `theorem physical_paired_double_spacing (c : Chart) (inc : incompressible c) {m s : ℝ} (pm : 0 < m) (ps : 0 < s) (ds : m ≠ s) (spec : ∀ᶠ y in 𝓝 (placed c c.base.coords), ∃ Q : Mat, Q.transpose * Q = 1 ∧ spatialB c y = BlockStress.conjugate Q (diagonal ![m,m,s])) : doubleSpacingGerm (spatialB c) m s (placed c c.base.coords) ∧ doubleSpacingGerm (pullMetric (placed c)) m s c.base.coords`
- [`Ericksen.Repeated.physical_paired_ruled_charts`](../../lean/Ericksen/PairedPhysicalRuledCharts.lean#L11) · PairedPhysicalRuledCharts.lean, line 11 · Lemma C.2 (p. 82); Lemma C.3 (p. 82)
  `theorem physical_paired_ruled_charts (c : Chart) (inc : incompressible c) {m s : ℝ} (pm : 0<m) (ps : 0<s) (ds : m≠s) (spec : ∀ᶠ y in 𝓝 (placed c c.base.coords),∃ Q : Mat,Q.transpose*Q=1 ∧ spatialB c y=BlockStress.conjugate Q (diagonal ![m,m,s])) : (nonplanarProjector (spatialB c) m s (placed c c.base.coords) → physicalRuledChart (spatialB c) m s (placed c c.base.coords)) ∧ (nonplanarProjector (pullMetric (placed c)) m s c.base.coords → physicalRuledChart (pullMetric (placed c)) m s c.base.coords)`
- [`Ericksen.Repeated.radial_rank_one_excluded`](../../lean/Ericksen/RepeatedRulingObstruction.lean#L9) · RepeatedRulingObstruction.lean, line 9 · Lemma C.4 (p. 82)
  `theorem radial_rank_one_excluded {v m : SurfacePoint → SurfacePoint} {K B : SurfacePoint → ℝ} {p : SurfacePoint} {t : ℝ} (pos : 0 < t) (distinct : t ≠ 1) (smooth : ∀ᶠ z in 𝓝 p, ContDiffAt ℝ 3 K z ∧ ContDiffAt ℝ 2 B z ∧ ContDiffAt ℝ 2 v z ∧ DifferentiableAt ℝ m z) (bracket : ∀ᶠ z in 𝓝 p, surfaceBracket v m z = K z • v z - B z • m z) (curvature : ∀ᶠ z in 𝓝 p, 1 = -(surfaceRate v B z + B z ^ 2) - (surfaceRate m K z + K z ^ 2) ∧ 1 = -(surfaceRate v B z + B z ^ 2) - (surfaceRate m K z + K z ^ 2) / t ^ 2) (work : ∀ᶠ z in 𝓝 p, surfaceRate v K z + surfaceRate m B z + 2 * K z * B z = 0) : K p ≠ 0 → False`
- [`Ericksen.Repeated.physical_paired_rank_one_axes`](../../lean/Ericksen/PhysicalRankOneAxis.lean#L44) · PhysicalRankOneAxis.lean, line 44 · Proposition C.5 (p. 83)
  `theorem physical_paired_rank_one_axes (c : Chart) (inc : incompressible c) {m s : ℝ} (pm : 0<m) (ps : 0<s) (ds : m≠s) (spec : ∀ᶠ y in 𝓝 (placed c c.base.coords),∃ Q : Mat,Q.transpose*Q=1 ∧ spatialB c y=BlockStress.conjugate Q (diagonal ![m,m,s])) : (nonplanarProjector (spatialB c) m s (placed c c.base.coords) → ∃ d : V,dot d d=1 ∧ ∀ᶠ q in 𝓝 (placed c c.base.coords),(spatialB c q).mulVec d=m • d) ∧ (nonplanarProjector (pullMetric (placed c)) m s c.base.coords → ∃ d : V,dot d d=1 ∧ ∀ᶠ q in 𝓝 c.base.coords,(pullMetric (placed c) q).mulVec d=m • d)`
- [`Ericksen.Repeated.physical_double_axes`](../../lean/Ericksen/DoubleStretchClassification.lean#L34) · DoubleStretchClassification.lean, line 34 · Proposition C.5 (p. 83)
  `theorem physical_double_axes (c : Chart) (inc : incompressible c) {m s : ℝ} (pm : 0<m) (ps : 0<s) (ds : m≠s) (spec : ∀ᶠ y in 𝓝 (placed c c.base.coords),∃ U : Mat,U.transpose*U=1 ∧ spatialB c y=BlockStress.conjugate U (diagonal ![m,m,s])) : (∃ d : V,dot d d=1 ∧ ∀ᶠ y in 𝓝 (placed c c.base.coords),(spatialB c y).mulVec d=m • d) ∧ (∃ d : V,dot d d=1 ∧ ∀ᶠ y in 𝓝 c.base.coords,(pullMetric (placed c) y).mulVec d=m • d)`

## A13 · Can the rank change here?

Prop. C.5, pp. 83–84 · Alternative argument

**Different proof.** The paper continues a chosen axis analytically. A formal route proves that the apparent rank boundary cannot occur locally.

**Formal scope.** The smooth fixed branch obtains its axis without assuming analyticity at that boundary.

- [`Ericksen.Repeated.physical_double_open_rank`](../../lean/Ericksen/PhysicalDoubleRank.lean#L38) · PhysicalDoubleRank.lean, line 38 · Proposition C.5 (p. 83)
  `theorem physical_double_open_rank {A : V→Mat} {Φ : V→V} {m s a b : ℝ} {x : V} {p : V→ℝ} (ds : m≠s) (pa : 0<a) (pb : 0<b) (ab : a≠b) (reg : ContDiffAt ℝ 3 Φ x) (sm : ∀ i j,ContDiffAt ℝ 4 (fun y=>A y i j) x) (spec : ∀ᶠ q in 𝓝 x,∃ U : Mat,U.transpose*U=1 ∧ A q=BlockStress.conjugate U (diagonal ![m,m,s])) (metric : ∀ᶠ q in 𝓝 x,pullMetric Φ q=a • (1:Mat)+(b-a) • simpleLineProjector m s (A q)) (bal : pressureBalances (fun q=>simpleLineProjector m s (A q)) p x) : (∀ᶠ q in 𝓝 x,nonplanarProjector A m s q) ∨ (∀ᶠ q in 𝓝 x,¬nonplanarProjector A m s q)`
- [`Ericksen.Repeated.double_stretch_classification`](../../lean/Ericksen/DoubleStretchClassification.lean#L54) · DoubleStretchClassification.lean, line 54 · Proposition C.5 (p. 83)
  `theorem double_stretch_classification (c : Chart) (inc : incompressible c) {m s : ℝ} (pm : 0<m) (ps : 0<s) (ds : m≠s) (spec : ∀ᶠ y in 𝓝 (placed c c.base.coords),∃ U : Mat,U.transpose*U=1 ∧ spatialB c y=BlockStress.conjugate U (diagonal ![m,m,s])) : doubleListed c`
- [`Ericksen.Repeated.homogeneous_germ_zero`](../../lean/Ericksen/PhysicalDoubleRank.lean#L13) · PhysicalDoubleRank.lean, line 13 · Proposition C.5 (p. 83)
  `theorem homogeneous_germ_zero {f : V→ℝ} {a : V→V→L[ℝ]ℝ} {x : V} (zero : f x=0) (ca : ContinuousAt a x) (law : ∀ᶠ q in 𝓝 x,HasFDerivAt f (f q • a q) q) : ∀ᶠ q in 𝓝 x,f q=0`
- [`Ericksen.Repeated.paired_double_open_rank`](../../lean/Ericksen/DoubleStretchClassification.lean#L12) · DoubleStretchClassification.lean, line 12 · Proposition C.5 (p. 83)
  `theorem paired_double_open_rank (c : Chart) (inc : incompressible c) {m s : ℝ} (pm : 0<m) (ps : 0<s) (ds : m≠s) (spec : ∀ᶠ y in 𝓝 (placed c c.base.coords),∃ U : Mat,U.transpose*U=1 ∧ spatialB c y=BlockStress.conjugate U (diagonal ![m,m,s])) : ((∀ᶠ y in 𝓝 (placed c c.base.coords),nonplanarProjector (spatialB c) m s y) ∨ ∀ᶠ y in 𝓝 (placed c c.base.coords),¬nonplanarProjector (spatialB c) m s y) ∧ ((∀ᶠ y in 𝓝 c.base.coords,nonplanarProjector (pullMetric (placed c)) m s y) ∨ ∀ᶠ y in 𝓝 c.base.coords,¬nonplanarProjector (pullMetric (placed c)) m s y)`
- [`Ericksen.Repeated.physical_double_listed`](../../lean/Ericksen/RepeatedLocalClassification.lean#L47) · RepeatedLocalClassification.lean, line 47 · Proposition C.5 (p. 83)
  `theorem physical_double_listed (c : Chart) (inc : incompressible c) {m s : ℝ} (pm : 0<m) (ps : 0<s) (ds : m≠s) (spec : ∀ᶠ q in 𝓝 (placed c c.base.coords),∃ R : Mat,R.transpose*R=1 ∧ spatialB c q=BlockStress.conjugate R (diagonal ![m,m,s])) (an : AnalyticAt ℝ (placed c) c.base.coords) : doubleListed c`

## A14 · From projector work to two shears

Sec. 12.2, D.1, pp. 42, 85–87 · Shared construction

**Same argument.** Both integrate the scaled coframe along one leaf and solve for two shears from the two mixed curvatures.

**Formal scope.** Lean derives the paired equations on the physical chart, including both distinct shear readings.

- [`Ericksen.OneTwist.developed_pair_gauss_codazzi`](../../lean/Ericksen/DevelopedPairGaussCodazzi.lean#L64) · DevelopedPairGaussCodazzi.lean, line 64 · Equation (D.1) (p. 87)
  `theorem developed_pair_gauss_codazzi {F J : Chart} {u v P Q : V → ℝ} {d₁ d₂ d₃ : ℝ} (base : J.base.coords=F.base.coords) (p₁ : 0<d₁) (p₂ : 0<d₂) (p₃ : 0<d₃) (ne : d₁≠d₂) (law : ∀ᶠ y in 𝓝 F.base.coords,sharedPairMetrics F J u v P Q d₁ d₂ d₃ y) : ∀ᶠ y in 𝓝 F.base.coords,pairedGaussCodazziAt u v P Q d₁ d₂ d₃ y`
- [`Ericksen.OneTwist.physical_paired_leaf_equations`](../../lean/Ericksen/PhysicalPairedLeafEquations.lean#L13) · PhysicalPairedLeafEquations.lean, line 13 · Lemma D.1 (p. 85)
  `theorem physical_paired_leaf_equations {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d) (normal : ∀ᶠ y in 𝓝 f.point,directorHelicity (principalColumn f.axes 0) y=0) : ∃ (F J : Chart) (u v P Q : V → ℝ),physicalLeafPair f F J u v P Q ∧ ∀ᶠ y in 𝓝 F.base.coords, pairedShapeAt F J u v P Q (d 1)⁻¹ (d 2)⁻¹ (d 0)⁻¹ y ∧ pairedGaussCodazziAt u v P Q (d 1)⁻¹ (d 2)⁻¹ (d 0)⁻¹ y ∧ pairedEvolutionAt u v P Q (d 1)⁻¹ (d 2)⁻¹ (d 0)⁻¹ y`
- [`Ericksen.OneTwist.physical_product_zero_return`](../../lean/Ericksen/PhysicalTwoTwistExclusion.lean#L108) · PhysicalTwoTwistExclusion.lean, line 108 · §15 (p. 46)
  `theorem physical_product_zero_return {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d) (zero : ∀ᶠ z in 𝓝 f.point,(∏ i,principalTwist f.axes i z)=0) : ∀ᶠ z in 𝓝 f.point,∀ i,principalTwist f.axes i z=0`

## A15 · An identity on an interval

D.2, pp. 87–89 · Equivalent elimination

**Translation.** Growth at infinity and coefficient comparison after clearing denominators detect the same incompatible leading terms.

**Formal scope.** Lean derives the profile alternatives on a genuine interval and excludes the two active twists.

- [`Ericksen.OneTwist.physical_shear_nonfreezing`](../../lean/Ericksen/PhysicalWeightNonfreezing.lean#L50) · PhysicalWeightNonfreezing.lean, line 50 · §D.2 (p. 87)
  `theorem physical_shear_nonfreezing {F J : Chart} {u v P Q : V → ℝ} {d₁ d₂ d₃ : ℝ} (base : J.base.coords=F.base.coords) (p₁ : 0<d₁) (p₂ : 0<d₂) (p₃ : 0<d₃) (d12 : d₁≠d₂) (d31 : d₃≠d₁) (d32 : d₃≠d₂) (law : ∀ᶠ y in 𝓝 F.base.coords,sharedPairMetrics F J u v P Q d₁ d₂ d₃ y) (p : pd 2 P F.base.coords≠0) (q : pd 1 Q F.base.coords≠0) : (¬∀ᶠ y in 𝓝 F.base.coords,pd 1 (crossWeight (fun x=> -u x-v x) P 2) y=0) ∧ (¬∀ᶠ y in 𝓝 F.base.coords,pd 2 (crossWeight v Q 1) y=0)`
- [`Ericksen.OneTwist.physical_shear_affine_rectangle`](../../lean/Ericksen/PhysicalShearAffines.lean#L54) · PhysicalShearAffines.lean, line 54 · §D.2 (p. 87)
  `theorem physical_shear_affine_rectangle {F J : Chart} {u v P Q : V → ℝ} {d₁ d₂ d₃ : ℝ} (base : J.base.coords=F.base.coords) (p₁ : 0<d₁) (p₂ : 0<d₂) (p₃ : 0<d₃) (d12 : d₁≠d₂) (d31 : d₃≠d₁) (d32 : d₃≠d₂) (law : ∀ᶠ y in 𝓝 F.base.coords,sharedPairMetrics F J u v P Q d₁ d₂ d₃ y) (p : pd 2 P F.base.coords≠0) (q : pd 1 Q F.base.coords≠0) {U : Set V} (near : U∈𝓝 F.base.coords) : let f:=crossWeight (fun t=> -u t-v t) P 2 let g:=crossWeight v Q 1 ∃ z : V, ∃ r a₀ a₁ b₀ b₁ : ℝ,0<r ∧ ∀ x∈Ioo (-r) r,∀ y∈Ioo (-r) r, let w:=leafRectangleMap z (x,y) w∈U ∧ sharedPairMetrics F J u v P Q d₁ d₂ d₃ w ∧ pd 2 P w≠0 ∧ pd 1 Q w≠0 ∧ pd 1 f w≠0 ∧ pd 2 g w≠0 ∧ shearAffinesAt f g P Q (d₃-d₁) (d₃-d₂) a₀ a₁ b₀ b₁ w`
- [`Ericksen.OneTwist.profile_rational_identity`](../../lean/Ericksen/ProfileRationalEquation.lean#L103) · ProfileRationalEquation.lean, line 103 · Equation (D.4) (p. 89)
  `theorem profile_rational_identity {f z T : ℝ → ℝ} {m n u v c r : ℝ} (hr : 0<r) (p : oneVariableProfile f z T m n u v c r) : profileResidual m n u v c=0`
- [`Ericksen.OneTwist.profile_residual_coefficients`](../../lean/Ericksen/ProfileCoefficientComparison.lean#L24) · ProfileCoefficientComparison.lean, line 24 · Equation (D.4) (p. 89)
  `theorem profile_residual_coefficients {m n u v c : ℝ} (id : profileResidual m n u v c=0) : -2*m^6*u=0 ∧ -2*m^5*(-2*c+3*m*v+10*n*u)=0 ∧ -128*n^5*(21*m*v+4*n*u)=0 ∧ -768*n^6*v=0`
- [`Ericksen.OneTwist.measured_quadratic_profiles`](../../lean/Ericksen/PhysicalProfileAlternatives.lean#L51) · PhysicalProfileAlternatives.lean, line 51 · Equation (D.4) (p. 89)
  `theorem measured_quadratic_profiles {F J : Chart} {u v P Q : V → ℝ} {d₁ d₂ d₃ : ℝ} {U : Set V} {s : V} {r a₀ a₁ b₀ b₁ : ℝ} (n₁ : d₁≠0) (n₂ : d₂≠0) (d12 : d₁≠d₂) (d31 : d₃≠d₁) (d32 : d₃≠d₂) (square : PhysicalGaussSquare F J u v P Q d₁ d₂ d₃ U s r a₀ a₁ b₀ b₁) : let a:=d₃-d₁ let b:=d₃-d₂ let ε:=shearOrientation (pd 2 P s) let η:=shearOrientation (pd 1 Q s) let f:=xShearRoot s (crossWeight (fun t=> -u t-v t) P 2) let g:=yShearRoot s (crossWeight v Q 1) let z:=signedShiftX s P Q let w:=signedShiftY s P Q a b let T`
- [`Ericksen.OneTwist.physical_two_twist_exclusion`](../../lean/Ericksen/PhysicalTwoTwistExclusion.lean#L56) · PhysicalTwoTwistExclusion.lean, line 56 · Proposition 13.1 (p. 44)
  `theorem physical_two_twist_exclusion {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d) : ¬∀ᶠ t in 𝓝 f.point,(twistSupport (principalTwist f.axes) t).card=2`

## A16 · Hessians without a global orbit space

E.1, pp. 90–93 · Local quotient

**Translation.** Lean projects the section velocities orthogonally to the orbit. This computes the paper's quotient metric locally.

**Formal scope.** The same Hessian sign contradiction follows without assuming a global quotient.

- [`Ericksen.OneTwist.measured_screw_hessian`](../../lean/Ericksen/DevelopedOrbitHessians.lean#L55) · DevelopedOrbitHessians.lean, line 55 · §E.1.2 (p. 92)
  `theorem measured_screw_hessian {r η E F b : P → ℝ} {x : P} {ω τ : ℝ} (hr : ContDiffAt ℝ 2 r x) (he : ContDiffAt ℝ 2 η x) (ho : ω≠0) (rp : 0<r x) (nzE : E x≠0) (nzF : F x≠0) (tt : orbitGram r η (screwTransverse ω τ) 0 0 =ᶠ[𝓝 x] E) (xx : orbitGram r η (screwTransverse ω τ) 1 1 =ᶠ[𝓝 x] F) (cross : orbitGram r η (screwTransverse ω τ) 0 1 =ᶠ[𝓝 x] fun _ => 0) (value : screwLength ω τ ∘ r =ᶠ[𝓝 x] b) : orthogonalOrbitHessian E F b x ((2*ω*τ)^2/(4*(b x)^3))`
- [`Ericksen.OneTwist.paired_orbit_twist_zero`](../../lean/Ericksen/PairedOrbitExclusion.lean#L46) · PairedOrbitExclusion.lean, line 46 · §E.1.2 (p. 92)
  `theorem paired_orbit_twist_zero {u v : P → ℝ} {z : P} {d₁ d₂ d₃ G : ℝ} (hu : ContDiffAt ℝ 2 u z) (hv : ContDiffAt ℝ 2 v z) (p₁ : 0<d₁) (_p₂ : 0<d₂) (p₃ : 0<d₃) (d₂₁ : d₂≠d₁) (d₂₃ : d₂≠d₃) (d₃₁ : d₃≠d₁) (volume : d₃*d₁*d₂=1) (rulers : ∀ᶠ y in 𝓝 z, orbitRuler 1 1 u v y (G^2/4*Real.exp (-4*v y)) ∧ orbitRuler d₃ d₁ u v y (d₂^2*(G^2/4*Real.exp (-4*v y)))) : G=0`
- [`Ericksen.OneTwist.physical_all_twists_zero`](../../lean/Ericksen/PhysicalTwoTwistExclusion.lean#L123) · PhysicalTwoTwistExclusion.lean, line 123 · §15 (p. 46)
  `theorem physical_all_twists_zero {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d) (bound : DimensionBound d) : ∀ᶠ z in 𝓝 f.point,∀ i,principalTwist f.axes i z=0`
- [`Ericksen.OneTwist.spectral_lapse_independence`](../../lean/Ericksen/TransverseLapseRigidity.lean#L89) · TransverseLapseRigidity.lean, line 89 · §E.1.1 (p. 90)
  `theorem spectral_lapse_independence {u v Q : V → ℝ} {z : V} {G d₁ d₂ d₃ : ℝ} (hu : ContDiffAt ℝ ∞ u z) (hv : ContDiffAt ℝ ∞ v z) (hQ : ContDiffAt ℝ ∞ Q z) (p₁ : 0<d₁) (p₂ : 0<d₂) (d₂₃ : d₂≠d₃) (d₃₁ : d₃≠d₁) (nz : G≠0) (data : ∀ᶠ y in 𝓝 z,lapseCurvatureData u v Q G (d₂-d₃) (d₂*(1-d₃/d₁)/2) ((d₁-d₂)*d₂/(4*d₁)) y) : ∀ᶠ y in 𝓝 z,pd 2 u y=0`
- [`Ericksen.OneTwist.paired_leaf_generators`](../../lean/Ericksen/LeafKillingDevelopment.lean#L81) · LeafKillingDevelopment.lean, line 81 · §E.1.2 (p. 92)
  `theorem paired_leaf_generators {u v Q : V → ℝ} {G k c h : ℝ} (F J : Chart) (base : J.base.coords=F.base.coords) (hu : ContDiffAt ℝ ∞ u F.base.coords) (hv : ContDiffAt ℝ ∞ v F.base.coords) (hQ : ContDiffAt ℝ ∞ Q F.base.coords) (nz : G≠0) (hk : k≠0) (hc : c≠0) (d : V) (data : ∀ᶠ y in 𝓝 F.base.coords,lapseCurvatureData u v Q G k c h y) (meters : ∀ᶠ y in 𝓝 F.base.coords,∀ A B, Tilt.derivativeMetric (placed F) y A B=adaptedLeafMetric u v Q (fun _ => 1) y A B ∧ Tilt.derivativeMetric (placed J) y A B=adaptedLeafMetric u v Q d y A B) : ∃ S T : Generator 0,S.field (placed F F.base.coords)≠0 ∧ T.field (placed J J.base.coords)≠0 ∧ ∀ᶠ y in 𝓝 F.base.coords,fderiv ℝ (placed F) y (basisVector 2)=S.field (placed F y) ∧ fderiv ℝ (placed J) y (basisVector 2)=T.field (placed J y)`
- [`Ericksen.OneTwist.physical_one_twist_exclusion`](../../lean/Ericksen/PhysicalOneTwistExclusion.lean#L42) · PhysicalOneTwistExclusion.lean, line 42 · Proposition 14.1 (p. 45)
  `theorem physical_one_twist_exclusion {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d) : ¬∀ᶠ y in 𝓝 f.point,(twistSupport (principalTwist f.axes) y).card=1`

## A17 · A cone belonging to one real net

F.2, pp. 96–99 · Finite projection

**Same argument.** Both isolate the zero fiber of the three defects and use grading to prove finiteness.

**Formal scope.** The dimension bound applies to a nine-coordinate patch closure. The unrestricted cone still needs J.

- [`Ericksen.OneTwist.physical_net_cone`](../../lean/Ericksen/NetConeCubic.lean#L46) · NetConeCubic.lean, line 46 · §F.2.2 (p. 97)
  `theorem physical_net_cone {d : V} (f : BasedFrame d) (pos : ∀ i, 0 < d i) (inj : Function.Injective d) (ord : 0 < netRatio (fun i => (d i)⁻¹)) (zero : ∀ᶠ y in 𝓝 f.point, ∀ i, principalTwist f.axes i y = 0) : ∃ F J L, physicalPrincipalNet f F J L ∧ let ρ := netRatio (fun i => (d i)⁻¹) let e := normalizedNetField L (Real.sqrt ρ) (Real.sqrt (ρ+1)) let B := normalizedNetBends L (Real.sqrt ρ) (Real.sqrt (ρ+1)) let S := netNineState e B ∃ U : Set V, IsOpen U ∧ F.base.coords ∈ U ∧ follows U S e netEvolutionFields ∧ netConeCubic (X : Fin 9 → MvPolynomial (Fin 9) ℂ) ∈ vanishingIdeal (netPatchCone U S) ∧ ∀ p ∈ vanishingIdeal (netPatchCone U S), ∀ w, netFieldWord w p ∈ vanishingIdeal (netPatchCone U S)`
- [`Ericksen.OneTwist.physical_net_defect_vertex`](../../lean/Ericksen/NetDefectVertex.lean#L54) · NetDefectVertex.lean, line 54 · §F.2.3 (p. 98)
  `theorem physical_net_defect_vertex {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ} (pos : ∀ i, 0 < d i) (inj : Function.Injective d) (net : physicalPrincipalNet f F J L) (ord : 0 < netRatio (fun i => (d i)⁻¹)) : let ρ := netRatio (fun i => (d i)⁻¹) let e := normalizedNetField L (Real.sqrt ρ) (Real.sqrt (ρ+1)) let B := normalizedNetBends L (Real.sqrt ρ) (Real.sqrt (ρ+1)) let S := netNineState e B ∃ U : Set V, IsOpen U ∧ F.base.coords ∈ U ∧ follows U S e netEvolutionFields ∧ {x ∈ netPatchCone U S | x 3+x 5=0 ∧ x 1+x 4=0 ∧ x 0+x 2=0} = {0}`
- [`Ericksen.OneTwist.net_defect_dimension`](../../lean/Ericksen/NetDefectDimension.lean#L32) · NetDefectDimension.lean, line 32 · §F.2.4 (p. 99)
  `theorem net_defect_dimension {U : Set V} {S : V → Vec 9} (onlyZero : ∀ x ∈ netPatchCone U S, x 3+x 5=0 → x 1+x 4=0 → x 0+x 2=0 → x=0) : let I := vanishingIdeal (netPatchCone U S) ringKrullDim (MvPolynomial (Fin 9) ℂ ⧸ I) ≤ 3 ∧ Algebra.trdeg ℂ (MvPolynomial (Fin 9) ℂ ⧸ I) ≤ 3`
- [`Ericksen.OneTwist.physical_net_dimension`](../../lean/Ericksen/NetDefectDimension.lean#L65) · NetDefectDimension.lean, line 65 · §F.2.4 (p. 99)
  `theorem physical_net_dimension {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d) (ord : 0 < netRatio (fun i => (d i)⁻¹)) (zero : ∀ᶠ y in 𝓝 f.point, ∀ i, principalTwist f.axes i y=0) : ∃ F J L, physicalPrincipalNet f F J L ∧ let ρ := netRatio (fun i => (d i)⁻¹) let e := normalizedNetField L (Real.sqrt ρ) (Real.sqrt (ρ+1)) let B := normalizedNetBends L (Real.sqrt ρ) (Real.sqrt (ρ+1)) let S := netNineState e B ∃ U : Set V, IsOpen U ∧ F.base.coords ∈ U ∧ follows U S e netEvolutionFields ∧ let I := vanishingIdeal (netPatchCone U S) {x ∈ netPatchCone U S | x 3+x 5=0 ∧ x 1+x 4=0 ∧ x 0+x 2=0} = {0} ∧ FiniteMeasurements (K:=ℂ) (fun i => Ideal.Quotient.mk I (netDefectMeasures i)) ∧ ringKrullDim (MvPolynomial (Fin 9) ℂ ⧸ I) ≤ 3 ∧ Algebra.trdeg ℂ (MvPolynomial (Fin 9) ℂ ⧸ I) ≤ 3 ∧ ∀ (y : (Fin 4 → ℝ) → V) (t : (Fin 4 → ℝ) → ℝ) (a : Fin 4 → ℝ), (∀ᶠ v in 𝓝 a, y v ∈ U ∧ 0<t v) → ∀ D : (Fin 4 → ℝ) →L[ℝ] (Fin 9 → ℝ), HasStrictFDerivAt (fun v j => t v^netStateWeight j*S (y v) j) D a → ¬Function.Injective D`

## A18 · How three dimensions force a motion

F.2–3, pp. 99, 108–109 · Rank and geometry

**Different proof.** The rank-three lift agrees. At lower rank Lean can prescribe an affine field in net coordinates and propagate its errors.

**Formal scope.** This realizes a kernel velocity locally, even when rank varies. It bypasses a separate transport construction.

- [`Ericksen.OneTwist.net_kernel_trial_propagates`](../../lean/Ericksen/NetKernelPropagation.lean#L12) · NetKernelPropagation.lean, line 12 · §F.3.12 (p. 108)
  `theorem net_kernel_trial_propagates {T : V → E × V} {p : V} (B : Fin 3 → E → E × V) (sm : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ T x) (sb : ∀ i,ContDiff ℝ ∞ (B i)) (rows : ∀ᶠ x in 𝓝 p,∀ i,fderiv ℝ T x (basisVector i)=Real.exp ((T x).2 i) • B i (T x).1) (v : V) (ker : (fderiv ℝ T p v).1=0) : let ℓ := (fderiv ℝ T p v).2 ∀ᶠ x in 𝓝 p, fderiv ℝ T x (netAffineTrial p v ℓ x)=(0,ℓ)`
- [`Ericksen.OneTwist.physical_rank_three_homothety`](../../lean/Ericksen/FullyCoupledStateRank.lean#L18) · FullyCoupledStateRank.lean, line 18 · §F.3.12 (p. 108); §F.2.4 (p. 99)
  `theorem physical_rank_three_homothety {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ} (pos : ∀ i,0<d i) (inj : Function.Injective d) (net : physicalPrincipalNet f F J L) (ord : 0<netRatio (fun i=>(d i)⁻¹)) (rank : Function.Injective (fderiv ℝ (physicalNetState d L) F.base.coords)) : ∃ X : V → V,ContDiffAt ℝ ∞ X F.base.coords ∧ ∀ᶠ y in 𝓝 F.base.coords, fderiv ℝ (physicalNetState d L) y (X y)=netEuler (physicalNetState d L y) ∧ netCommonRate L (fun i=>(d i)⁻¹) X 1 y`
- [`Ericksen.OneTwist.physical_fully_coupled_state_rank_le_two`](../../lean/Ericksen/FullyCoupledStateRank.lean#L63) · FullyCoupledStateRank.lean, line 63 · §F.3.12 (p. 108); §F.2.4 (p. 99)
  `theorem physical_fully_coupled_state_rank_le_two {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ} (pos : ∀ i,0<d i) (inj : Function.Injective d) (lo : d 2<d 1) (hi : d 1<d 0) (net : physicalPrincipalNet f F J L) (coupled : ∀ i j,i≠j → netD L i (L j) F.base.coords≠0) : ∀ᶠ y in 𝓝 F.base.coords,Module.finrank ℝ (LinearMap.range (fderiv ℝ (physicalNetState d L) y).toLinearMap)≤2`
- [`Ericksen.OneTwist.net_scaled_rank_obstruction`](../../lean/Ericksen/NetDefectDimension.lean#L48) · NetDefectDimension.lean, line 48 · §F.2.4 (p. 99)
  `theorem net_scaled_rank_obstruction {U : Set V} {S : V → Vec 9} (onlyZero : ∀ x ∈ netPatchCone U S, x 3+x 5=0 → x 1+x 4=0 → x 0+x 2=0 → x=0) (y : (Fin 4 → ℝ) → V) (t : (Fin 4 → ℝ) → ℝ) (a : Fin 4 → ℝ) (patch : ∀ᶠ v in 𝓝 a, y v ∈ U ∧ 0<t v) (D : (Fin 4 → ℝ) →L[ℝ] (Fin 9 → ℝ)) (hd : HasStrictFDerivAt (fun v j => t v^netStateWeight j*S (y v) j) D a) : ¬Function.Injective D`
- [`Ericksen.OneTwist.physical_net_euler_tangent`](../../lean/Ericksen/NetScalingTangency.lean#L58) · NetScalingTangency.lean, line 58 · §F.2.4 (p. 99)
  `theorem physical_net_euler_tangent {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ} (pos : ∀ i, 0<d i) (inj : Function.Injective d) (net : physicalPrincipalNet f F J L) (ord : 0 < netRatio (fun i => (d i)⁻¹)) : let ρ := netRatio (fun i => (d i)⁻¹) let S := netNineState (normalizedNetField L (Real.sqrt ρ) (Real.sqrt (ρ+1))) (normalizedNetBends L (Real.sqrt ρ) (Real.sqrt (ρ+1))) ∀ᶠ z in 𝓝 F.base.coords, Function.Injective (fderiv ℝ S z) → ∃! w : V, fderiv ℝ S z w = netEuler (S z)`
- [`Ericksen.OneTwist.physical_regular_kernel_section`](../../lean/Ericksen/SmoothNetKernelSections.lean#L47) · SmoothNetKernelSections.lean, line 47 · §F.3.12 (p. 108)
  `theorem physical_regular_kernel_section {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ} (net : physicalPrincipalNet f F J L) {k : ℕ} (small : k<3) (rank : ∀ᶠ y in 𝓝 F.base.coords,Module.finrank ℝ (LinearMap.range (fderiv ℝ (physicalNetState d L) y).toLinearMap)=k) : let S:=physicalNetState d L ∃ Y : V → V,ContDiffAt ℝ ∞ Y F.base.coords ∧ ∀ᶠ y in 𝓝 F.base.coords,Y y≠0 ∧ fderiv ℝ S y (Y y)=0`
- [`Ericksen.OneTwist.physical_prescribed_net_parallel`](../../lean/Ericksen/PhysicalNetParallelSection.lean#L11) · PhysicalNetParallelSection.lean, line 11 · §F.3.12 (p. 108)
  `theorem physical_prescribed_net_parallel {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ} (pos : ∀ i,0<d i) (inj : Function.Injective d) (net : physicalPrincipalNet f F J L) (ord : 0<netRatio (fun i=>(d i)⁻¹)) (v : V) (ker : fderiv ℝ (physicalNetState d L) F.base.coords v=0) : let p:=F.base.coords let ρ:=netRatio (fun i=>(d i)⁻¹) let ℓ : V`
- [`Ericksen.OneTwist.physical_net_commuting_of_singular`](../../lean/Ericksen/PhysicalNetParallelSection.lean#L45) · PhysicalNetParallelSection.lean, line 45 · §F.3.12 (p. 108)
  `theorem physical_net_commuting_of_singular {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ} (pos : ∀ i,0<d i) (inj : Function.Injective d) (net : physicalPrincipalNet f F J L) (ord : 0<netRatio (fun i=>(d i)⁻¹)) (sing : ¬Function.Injective (fderiv ℝ (physicalNetState d L) F.base.coords)) : netCommutingGerm d L F.base.coords`

## A19 · A third metric as a test of two flat ones

F.3, pp. 99–108 · Geometry of the real exclusion

**Same argument.** Both use the inverse pencil to produce an affine lapse and then test a complete auxiliary development.

**Formal scope.** Lean constructs the needed sections. The argument still needs a separate treatment of a null gradient.

- [`Ericksen.OneTwist.physical_signed_transverse_exclusion`](../../lean/Ericksen/FullyCoupledSimilarityExclusion.lean#L26) · FullyCoupledSimilarityExclusion.lean, line 26 · §F.3.2 (p. 100); §F.3.12 (p. 108)
  `theorem physical_signed_transverse_exclusion {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ} {X : V → V} {γ : ℝ} (pos : ∀ k,0<d k) (inj : Function.Injective d) (lo : d 2<d 1) (hi : d 1<d 0) (net : physicalPrincipalNet f F J L) (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun k=>(d k)⁻¹) X γ y) (coupled : ∀ i j,i≠j → netD L i (L j) F.base.coords≠0) (trans : ∀ i,X F.base.coords i≠0) : False`
- [`Ericksen.OneTwist.physical_simultaneous_nonnull_transverse`](../../lean/Ericksen/PhysicalTransversePole.lean#L47) · PhysicalTransversePole.lean, line 47 · §F.3.12 (p. 108)
  `theorem physical_simultaneous_nonnull_transverse {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ} {X : V → V} {γ : ℝ} (pos : ∀ k,0<d k) (inj : Function.Injective d) (lo : d 2<d 1) (hi : d 1<d 0) (net : physicalPrincipalNet f F J L) (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X γ y) (live : γ=0 → X F.base.coords≠0) (coupled : ∀ k m,k≠m → netD L k (L m) F.base.coords≠0) : ∃ᶠ p in 𝓝 F.base.coords,∀ᶠ y in 𝓝 p,(∀ i,X y i≠0) ∧ netLapseNorm L (fun k=>d k-d 1) 1 0 2 y≠0`
- [`Ericksen.OneTwist.complete_section_of_energy`](../../lean/Ericksen/CompleteSectionMetric.lean#L56) · CompleteSectionMetric.lean, line 56 · §F.3.5 (p. 103)
  `theorem complete_section_of_energy {P : ℝ × ℝ → V} (reg : ContDiff ℝ 1 P) {c C : ℝ} (hc : 0<c) (energy : ∀ p h : ℝ × ℝ,let u:=fderiv ℝ P p h c*(h.1^2+h.2^2)≤dot u u ∧ dot u u≤C*(h.1^2+h.2^2)) : completeSectionMetric P`
- [`Ericksen.OneTwist.net_pencil_section`](../../lean/Ericksen/NetPoleCurvatureRows.lean#L14) · NetPoleCurvatureRows.lean, line 14 · §F.3.1 (p. 99)
  `theorem net_pencil_section (t : V) (B : Vec 6) (D : Fin 3 → Vec 6) {i j n : Fin 3} (ij : i≠j) (ni : n≠i) (nj : n≠j) : netPencilRow t B D i j j i = -(t i*(netSlope (D i) i j+(netSlope B i j)^2)+t j*(netSlope (D j) j i+(netSlope B j i)^2)+ t n*netSlope B n i*netSlope B n j)`
- [`Ericksen.OneTwist.physical_similarity_transverse_patch`](../../lean/Ericksen/PhysicalTransversePole.lean#L25) · PhysicalTransversePole.lean, line 25 · §F.3.12 (p. 108)
  `theorem physical_similarity_transverse_patch {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ} {X : V → V} {γ : ℝ} (pos : ∀ k,0<d k) (inj : Function.Injective d) (lo : d 2<d 1) (hi : d 1<d 0) (net : physicalPrincipalNet f F J L) (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X γ y) (live : γ=0 → X F.base.coords≠0) (coupled : ∀ k m,k≠m → netD L k (L m) F.base.coords≠0) : ∃ O S : Set V,IsOpen O ∧ F.base.coords∈O ∧ IsOpen S ∧ S⊆O ∧ O⊆closure S ∧ ∀ y∈O,(y∈S ↔ ∀ i,X y i≠0)`
- [`Ericksen.OneTwist.physical_cover_generators`](../../lean/Ericksen/GlobalCoverSimilarities.lean#L46) · GlobalCoverSimilarities.lean, line 46 · §F.3.5 (p. 103)
  `theorem physical_cover_generators {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ} {X : V → V} {γ : ℝ} (inj : Function.Injective d) (net : physicalPrincipalNet f F J L) (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X γ y) (A B : V → V) (a : ∀ z,AnalyticAt ℝ A z) (b : ∀ z,AnalyticAt ℝ B z) (ea : A =ᶠ[𝓝 0] (placed F ∘ materialCoverMap F.base.coords (X F.base.coords) (fun i=>netAxisRate L X γ i F.base.coords))) (eb : B =ᶠ[𝓝 0] (placed J ∘ materialCoverMap F.base.coords (X F.base.coords) (fun i=>netAxisRate L X γ i F.base.coords))) : ∃ r s : Generator (-γ),∀ z,fderiv ℝ A z (basisVector 2)=r.field (A z) ∧ fderiv ℝ B z (basisVector 2)=s.field (B z)`

## A20 · The null lapse and a rank-one matrix

F.S2 and (N6), pp. 104–106 · Alternative proof

**Different proof.** The paper distinguishes algebraic and transcendental profiles. Lean proves finiteness on a cone of rank-one matrices.

**Formal scope.** Lean proves F.S2 and a stronger finiteness statement. The paper's continuation and valuation arguments are bypassed.

- [`Ericksen.OneTwist.finite_dimensional_affine_shifts`](../../lean/Ericksen/AffineShiftRigidity.lean#L99) · AffineShiftRigidity.lean, line 99 · Lemma F.S2 (p. 104)
  `theorem finite_dimensional_affine_shifts (a b u v : ℝ) (_ : a<b) (huv : u<v) (F A B : ℝ → ℝ) (profile : ∀ z∈Ioo u v, AnalyticAt ℝ F z ∧ deriv (deriv F) z≠0) (ca : ContinuousOn A (Ioo a b)) (cb : ContinuousOn B (Ioo a b)) (_ : ∀ x∈Ioo a b,∀ z∈Ioo u v,F z+A x+B x*z≠0) (q : Ioo a b → Ioo u v → ℂ) (cont : ∀ x, Continuous (q x)) (law : ∀ x z,(q x z)^2*((F z+A x+B x*z : ℝ) : ℂ)=1) (finite : ∃ E : Submodule ℂ (Ioo u v → ℂ),Module.Finite ℂ E ∧ ∀ x,q x∈E) : ∀ x∈Ioo a b,∀ y∈Ioo a b,A x=A y ∧ B x=B y`
- [`Ericksen.OneTwist.finite_affine_shift_pairs`](../../lean/Ericksen/AffineShiftRigidity.lean#L38) · AffineShiftRigidity.lean, line 38 · Lemma F.S2 (p. 104)
  `theorem finite_affine_shift_pairs {X : Type} {u v : ℝ} (F : ℝ → ℝ) (curv : ∀ z ∈ Ioo u v, deriv (deriv F) z ≠ 0) (A B : X → ℝ) (q : X → Ioo u v → ℂ) (cont : ∀ x, Continuous (q x)) (E : Submodule ℂ (Ioo u v → ℂ)) [Module.Finite ℂ E] (mem : ∀ x, q x ∈ E) (value : Ioo u v → ℂ) (p : Ioo u v) (hp : value p ≠ 0) (law : ∀ x z, q x z ^ 2 * ((F z + A x + B x*z.val : ℝ) : ℂ) = value z) : (range fun x => (A x,B x)).Finite`
- [`Ericksen.OneTwist.finite_rank_one_readings`](../../lean/Ericksen/RankOneReadings.lean#L37) · RankOneReadings.lean, line 37 · §F.3.7 (p. 104)
  `theorem finite_rank_one_readings {I J Z : Type} [Fintype I] [Fintype J] (row : Z → I × J → ℂ) (vertex : ∀ M, minorZero M → (∀ z, ∑ p, row z p * M p = 0) → M = 0) (value : Z → ℂ) : {M | minorZero M ∧ ∀ z, ∑ p, row z p * M p = value z}.Finite`
- [`Ericksen.OneTwist.finite_square_basis`](../../lean/Ericksen/AffineShiftRigidity.lean#L11) · AffineShiftRigidity.lean, line 11 · Lemma F.S2 (p. 104)
  `theorem finite_square_basis {X Z : Type} [TopologicalSpace Z] (q : X → Z → ℂ) (cont : ∀ x, Continuous (q x)) (E : Submodule ℂ (Z → ℂ)) [Module.Finite ℂ E] (mem : ∀ x, q x ∈ E) : ∃ (n : ℕ) (f : Fin n → Z → ℂ), LinearIndependent ℂ f ∧ (∀ i, Continuous (f i)) ∧ ∀ x, ∃ c : Fin n → ℂ, ∀ z, ∑ i, c i * f i z = q x z ^ 2`
- [`Ericksen.OneTwist.finite_sample_rows`](../../lean/Ericksen/RankOneReadings.lean#L9) · RankOneReadings.lean, line 9 · §F.3.7 (p. 104)
  `theorem finite_sample_rows {Z α : Type} [Fintype α] (row : Z → α → ℂ) : ∃ t : Finset Z, ∀ M : α → ℂ, (∀ z ∈ t, ∑ i, row z i * M i = 0) → ∀ z, ∑ i, row z i * M i = 0`
- [`Ericksen.OneTwist.affine_columns_regular`](../../lean/Ericksen/SeparatedFunctionProducts.lean#L50) · SeparatedFunctionProducts.lean, line 50 · §F.3.7 (p. 104)
  `theorem affine_columns_regular {u v : ℝ} {F : ℝ → ℝ} (curv : ∀ z ∈ Ioo u v, deriv (deriv F) z ≠ 0) {I : Type} [Fintype I] (f : I → Ioo u v → ℂ) (ind : LinearIndependent ℂ f) (cont : ∀ i, Continuous (f i)) (a : I → ℂ) (b : Fin 3 → ℂ) (h : ∀ z, (∑ i, a i*f i z)*(∑ j, b j*affineColumns F j z) = 0) : a = 0 ∨ b = 0`
- [`Ericksen.OneTwist.physical_nonnull_lapse_subpatch`](../../lean/Ericksen/PhysicalNullLapseExclusion.lean#L79) · PhysicalNullLapseExclusion.lean, line 79 · §F.3.8 (p. 105)
  `theorem physical_nonnull_lapse_subpatch {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ} (pos : ∀ i,0<d i) (inj : Function.Injective d) (lo : d 2<d 1) (hi : d 1<d 0) (net : physicalPrincipalNet f F J L) (bend₂₁ : netD L 2 (L 1) F.base.coords≠0) (bend₁₂ : netD L 1 (L 2) F.base.coords≠0) (bend₀₁ : netD L 0 (L 1) F.base.coords≠0) {O : Set V} (near : O∈𝓝 F.base.coords) : ∃ S : Set V,IsOpen S ∧ S.Nonempty ∧ S⊆O ∧ ∀ y∈S,netLapseNorm L (fun i=>d i-d 1) 1 0 2 y≠0`
- [`Ericksen.OneTwist.connected_affine_shifts`](../../lean/Ericksen/AffineShiftRigidity.lean#L74) · AffineShiftRigidity.lean, line 74 · Lemma F.S2 (p. 104)
  `theorem connected_affine_shifts {a b u v : ℝ} (F A B : ℝ → ℝ) (curv : ∀ z ∈ Ioo u v, deriv (deriv F) z ≠ 0) (ca : ContinuousOn A (Ioo a b)) (cb : ContinuousOn B (Ioo a b)) (q : Ioo a b → Ioo u v → ℂ) (cont : ∀ x, Continuous (q x)) (E : Submodule ℂ (Ioo u v → ℂ)) [Module.Finite ℂ E] (mem : ∀ x, q x ∈ E) (value : Ioo u v → ℂ) (p : Ioo u v) (hp : value p ≠ 0) (law : ∀ x z, q x z ^ 2 * ((F z+A x+B x*z.val : ℝ) : ℂ) = value z) : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, A x = A y ∧ B x = B y`
- [`Ericksen.OneTwist.null_shift_coefficients`](../../lean/Ericksen/NullLapseShiftReduction.lean#L39) · NullLapseShiftReduction.lean, line 39 · §F.3.8 (p. 105)
  `theorem null_shift_coefficients {a b u v d ν : ℝ} (pa : 0≤a) (ab : a<b) (uv : u<v) (nu : ν≠0) (F G : ℝ → ℝ) (U : ℝ → ℝ → ℝ) (curv : ∀ z∈Ioo u v, deriv (deriv F) z≠0) (cg : ContinuousOn G (Ioo a b)) (cu : ∀ x∈Ioo a b, ContinuousOn (U x) (Ioo u v)) {n : ℕ} (c : Fin n → ℝ → ℝ) (f : Fin n → ℝ → ℝ) (repr : ∀ x∈Ioo a b, ∀ z∈Ioo u v, U x z = ∑ i, c i x*f i z) (n6 : ∀ x∈Ioo a b, ∀ z∈Ioo u v, (U x z/x)^2*((Real.sqrt x)^5*G x+2*d/Real.sqrt x*z+3/4*F z)=ν*deriv (deriv F) z) : d=0 ∧ ∃ g : ℝ, ∀ x∈Ioo a b, G x=g/(Real.sqrt x)^5`

## A21 · From four zero bends to a logarithm

F.4–5, pp. 109–110 · Explicit change of coordinates

**Translation.** The paper compares two complex exponentials. Lean works with real principal parameters and the same linear change of angle.

**Formal scope.** Lean recovers the affine and logarithmic rows, treating the zero-slope case separately.

- [`Ericksen.OneTwist.physical_net_four_zero_label`](../../lean/Ericksen/PhysicalNetFixedDirection.lean#L12) · PhysicalNetFixedDirection.lean, line 12 · §F.4.1 (p. 109)
  `theorem physical_net_four_zero_label {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ} (pos : ∀ i,0<d i) (inj : Function.Injective d) (lo : d 2<d 1) (hi : d 1<d 0) (net : physicalPrincipalNet f F J L) : ∃ σ : Equiv.Perm (Fin 3),netFourZero (netLabelLengths σ L) (netLabelChart σ F).base.coords`
- [`Ericksen.Plane.reciprocal_flat_rectangle`](../../lean/Ericksen/PlaneReciprocal.lean#L46) · PlaneReciprocal.lean, line 46 · §F.5 (p. 109); §H.4 (p. 126)
  `theorem reciprocal_flat_rectangle (w : ℝ → ℝ → ℝ) {I J : Set ℝ} {x₀ y₀ : ℝ} (oi : IsOpen I) (oj : IsOpen J) (ci : Convex ℝ I) (cj : Convex ℝ J) (xi : x₀∈I) (yj : y₀∈J) (pos : ∀ x∈I,∀ y∈J,0<w x y) (horizontal : ∀ y∈J,∀ x∈I,let g`
- [`Ericksen.Plane.listed_of_principal_rectangle`](../../lean/Ericksen/PlaneClassification.lean#L114) · PlaneClassification.lean, line 114 · §F.5 (p. 109); §H.4 (p. 126)
  `theorem listed_of_principal_rectangle (c : Chart) (F : V → V) (o : V) (mark : F o=c.base.coords) (sm : ContDiffAt ℝ 2 F o) (nonaff : ∀ L : V →L[ℝ] V,∀ k : V,¬placed c =ᶠ[𝓝 c.base.coords] fun x => L x+k) (w : ℝ → ℝ → ℝ) (a b E : ℝ) (pa : 0<a) (pb : 0<b) (volume : a*b*E=1) (src : pullMetric F =ᶠ[𝓝 o] principalMetric w 1 1 1) (dst : pullMetric (placed c ∘ F) =ᶠ[𝓝 o] principalMetric w a b E) {I J : Set ℝ} (oi : IsOpen I) (oj : IsOpen J) (ci : Convex ℝ I) (cj : Convex ℝ J) (xi : o 0∈I) (yj : o 1∈J) (pos : ∀ x∈I,∀ y∈J,0<w x y) (flatX : ∀ y∈J,∀ x∈I,let g`
- [`Ericksen.OneTwist.physical_net_one_sided_umbilical`](../../lean/Ericksen/NetOneSidedUmbilicity.lean#L9) · NetOneSidedUmbilicity.lean, line 9 · §F.4.1 (p. 109)
  `theorem physical_net_one_sided_umbilical {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ} (pos : ∀ i,0<d i) (inj : Function.Injective d) (net : physicalPrincipalNet f F J L) (pLive : netBends L F.base.coords 0≠0) (qZero : ∀ᶠ x in 𝓝 F.base.coords,netBends L x 2=0) : let b`
- [`Ericksen.Plane.coordinates_of_principal_angle_axis`](../../lean/Ericksen/PrincipalParameters.lean#L87) · PrincipalParameters.lean, line 87 · §F.5 (p. 109); §H.4 (p. 126)
  `theorem coordinates_of_principal_angle_axis {c : Chart} (h : PrincipalAngle c) : ∃ p : PrincipalCoordinates c,fderiv ℝ p.params p.mark (basisVector 2)=h.pose.Q.mulVec (basisVector 2)`
- [`Ericksen.Plane.integrate_separated_metric`](../../lean/Ericksen/PlaneStretchCoordinates.lean#L71) · PlaneStretchCoordinates.lean, line 71 · §F.5 (p. 109); §H.4 (p. 126)
  `theorem integrate_separated_metric (F : V → V) (o : V) (w : ℝ → ℝ → ℝ) (a b E p B q D : ℝ) (sm : ContDiffAt ℝ 2 F o) (posN : 0<p*o 0+B) (posD : 0<q*o 1+D) (shape : ∀ᶠ z in 𝓝 o,w (z 0) (z 1)=(p*z 0+B)/(q*z 1+D)) (metric : pullMetric F =ᶠ[𝓝 o] principalMetric w a b E) : let n:=p*o 0+B; let d:=q*o 1+D; let G:=integratedParameters o n d p q pullMetric (F ∘ G) =ᶠ[𝓝 0] expMetric (p/2) (q/2) (n*d) a b E`
- [`Ericksen.OneTwist.physical_zero_twist_listed`](../../lean/Ericksen/PhysicalZeroTwistReturn.lean#L62) · PhysicalZeroTwistReturn.lean, line 62 · §F.5 (p. 109)
  `theorem physical_zero_twist_listed {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d) (lo : d 2<d 1) (hi : d 1<d 0) (zero : ∀ᶠ y in 𝓝 f.point,∀ i,principalTwist f.axes i y=0) : netListedAlternatives f.chart`

## A22 · Why precisely seventeen readings?

G.1, pp. 112–116 · Reconstruction

**Same argument.** Both solve the same three systems and retain the same six first and two second derivative readings.

**Formal scope.** Lean proves the evolution equations for measured frames. Consistency of the remaining rows is essential.

- [`Ericksen.Frame.state_follows`](../../lean/Ericksen/FrameEvolution.lean#L185) · FrameEvolution.lean, line 185 · §G.1 (p. 112); §G.1.2 (p. 115); Theorem 16.1 (p. 50)
  `theorem state_follows (a : FirstSystem U e x d r) : follows U (state17 e x) e (circuit d r)`
- [`Ericksen.Frame.first_recovery`](../../lean/Ericksen/FrameRecovery.lean#L12) · FrameRecovery.lean, line 12 · §G.1 (p. 112); §G.1.2 (p. 115); Theorem 16.1 (p. 50)
  `theorem first_recovery (d : Vec 3) (s : Spectrum d) (v : Vec 27) : firstSolve d (firstRows d v) (fun j => v (qSlot j)) = v`
- [`Ericksen.Frame.debts_vanish`](../../lean/Ericksen/FrameClosure.lean#L47) · FrameClosure.lean, line 47 · §G.1 (p. 112); §G.1.2 (p. 115); Theorem 16.1 (p. 50)
  `theorem debts_vanish (a : FirstSystem U e x d r) {y : V} (hy : y ∈ U) : (∀ s, eval (state17 e x y) (lowerDebt d r s) = 0) ∧ (∀ s, eval (state17 e x y) (thirdDebt d r s) = 0)`
- [`Ericksen.Frame.qSlot`](../../lean/Ericksen/FrameRows.lean#L26) · FrameRows.lean, line 26 · State interface (direct source)
  `def qSlot : Fin 6 → Fin 27 := ![10,18,19,23,24,26]`
- [`Ericksen.Frame.tSlot`](../../lean/Ericksen/FrameRows.lean#L27) · FrameRows.lean, line 27 · State interface (direct source)
  `def tSlot : Fin 2 → Fin 18 := ![12,16]`
- [`Ericksen.Frame.second_recovery`](../../lean/Ericksen/FrameRecovery.lean#L25) · FrameRecovery.lean, line 25 · §G.1 (p. 112); §G.1.2 (p. 115); Theorem 16.1 (p. 50)
  `theorem second_recovery (ρ : ℝ) (hn : ρ ≠ 0) (hg : ρ+1 ≠ 0) (v : Vec 18) : secondSolve ρ (secondRows ρ v) (fun j => v (tSlot j)) = v`
- [`Ericksen.Frame.third_recovery`](../../lean/Ericksen/FrameRecovery.lean#L72) · FrameRecovery.lean, line 72 · §G.1 (p. 112); §G.1.2 (p. 115); Theorem 16.1 (p. 50)
  `theorem third_recovery (ρ : ℝ) (hn : ρ ≠ 0) (hg : ρ+1 ≠ 0) (v : Vec 54) : thirdSolve ρ (thirdRows ρ v) = v`

## A23 · Singular images and a fourth variation

G.1–2, pp. 115–117 · Dimension interface

**Scope.** Lean uses the paper's four-parameter argument, valid even at singular points of the complex image.

**Formal scope.** The proof needs actual germs to give compatible states. The reverse realization assertion is outside this implication.

- [`Ericksen.RealRank.dimension_of_injective_derivative`](../../lean/Ericksen/RealRank.lean#L43) · RealRank.lean, line 43 · §16.1 (p. 50); §16.2 (p. 51); §G.2 (p. 116); Lemma G.1 (p. 117)
  `theorem dimension_of_injective_derivative {n k : ℕ} (I : Ideal (MvPolynomial (Fin n) ℂ)) (f : (Fin k → ℝ) → Fin n → ℝ) (a : Fin k → ℝ) (D : (Fin k → ℝ) →L[ℝ] (Fin n → ℝ)) (hd : HasStrictFDerivAt f D a) (inj : Function.Injective D) (van : ∀ᶠ u in 𝓝 a, ∀ Q ∈ I, eval (fun j => (f u j : ℂ)) Q = 0) : (k : Cardinal) ≤ Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ ⧸ I)`
- [`Ericksen.Frame.kernel_at`](../../lean/Ericksen/FrameRank.lean#L28) · FrameRank.lean, line 28 · §16.1 (p. 50); §16.2 (p. 51); §G.2 (p. 116); Lemma G.1 (p. 117)
  `theorem kernel_at (d : Vec 3) (bound : DimensionBound d) {P : Set V} {e : Fin 3 → V → V} {x : V → Vec 9} (h : SmoothSystem P e x d) {y : V} (hy : y ∈ P) : ∃ v : Vec 4, v ≠ 0 ∧ motionColumns d (state17 e x y) v = 0`
- [`Ericksen.Frame.scaled_compatibility`](../../lean/Ericksen/FrameScale.lean#L105) · FrameScale.lean, line 105 · §16.1 (p. 50); §16.2 (p. 51); §G.2 (p. 116); Lemma G.1 (p. 117)
  `theorem scaled_compatibility (h : SmoothSystem P e x d) {y : V} (hy : y ∈ P) (t : ℝ) (Q : MvPolynomial (Fin 17) ℂ) (hq : Q ∈ paperIdeal d) : eval (fun j => (dilation t (state17 e x y) j : ℂ)) Q = 0`
- [`Ericksen.Frame.complex_compatibility`](../../lean/Ericksen/FrameClosure.lean#L105) · FrameClosure.lean, line 105 · §G.1 (p. 112); §G.1.2 (p. 115); Theorem 16.1 (p. 50)
  `theorem complex_compatibility (a : FirstSystem U e x d r) (hs : ∀ y ∈ U, ∀ j, ContDiffAt ℝ 2 (fun z => state17 e x z j) y) {y : V} (hy : y ∈ U) (Q : MvPolynomial (Fin 17) ℂ) (hQ : Q ∈ reducedIdeal (circuit d r) (seeds d r ∪ {P | ∃ i j l, P = defect (circuit d r) bracketPoly i j l})) : eval (fun j => (state17 e x y j : ℂ)) Q = 0`
- [`Ericksen.Plane.compatible_zero_brackets`](../../lean/Ericksen/ZeroTwistFibre.lean#L44) · ZeroTwistFibre.lean, line 44 · Theorem G.S1 (p. 116)
  `theorem compatible_zero_brackets {d : V} (spec : Spectrum d) {x : Fin 17 → ℂ} (hx : x∈zeroLocus (paperIdeal d)) (br : complexBrackets x=0) : x=0`
- [`Ericksen.Frame.DimensionBound`](../../lean/Ericksen/FrameRank.lean#L11) · FrameRank.lean, line 11 · State interface (direct source)
  `def DimensionBound (d : Vec 3) : Prop := Algebra.trdeg ℂ (MvPolynomial (Fin 17) ℂ ⧸ paperIdeal d) ≤ 3`
- [`Ericksen.AppendixJ.Integration.ordered_spectral_dimension`](../../lean-appendix-j/integration/PaperClassification.lean#L13) · PaperClassification.lean, line 13 · Theorem 16.1 (p. 50); Theorem J.S1 (p. 175)
  `theorem ordered_spectral_dimension : Variable.orderedSpectralDimensionBound`

## A24 · Transporting a relation as an affine field

Lemma G.1, p. 117 · Alternative construction

**Different proof.** The paper transports a kernel vector by flatness. Lean fixes the only possible affine field and propagates its errors.

**Formal scope.** Lean realizes the same prescribed velocity and rate locally. It bypasses the abstract path-independence proof.

- [`Ericksen.Frame.prescribed_affine_motion`](../../lean/Ericksen/AffineGerm.lean#L59) · AffineGerm.lean, line 59 · §16.1 (p. 50); §16.2 (p. 51); §G.2 (p. 116); Lemma G.1 (p. 117)
  `theorem prescribed_affine_motion (h : SmoothSystem P e x d) (cn : frameConnection P e x d) (metric : ∀ y ∈ P, gram (fun i => e i y) d) (units : ∀ i, d i ≠ 0) {y : V} (hy : y ∈ P) (v : V) (γ : ℝ) (ker : reading (state17 e x) γ y v = 0) : ∃ A : V →L[ℝ] V, ∃ b : V, affineField A b y = v ∧ ∀ᶠ z in 𝓝 y, z ∈ P ∧ reading (state17 e x) γ z (affineField A b z) = 0 ∧ ∀ i, bracket (e i) (affineField A b) z = γ • e i z`
- [`Ericksen.Frame.realize_frame_kernel`](../../lean/Ericksen/CommonSimilarity.lean#L54) · CommonSimilarity.lean, line 54 · Lemma G.1 (p. 117); §H.7.1 (p. 134)
  `theorem realize_frame_kernel {P : Set V} (c : Chart) (d : Vec 3) (e : Fin 3 → V → V) (h : SmoothSystem P e (measured e d) d) (cn : frameConnection P e (measured e d) d) (sub : P ⊆ c.target) (units : ∀ i, d i ≠ 0) (gc : ∀ z ∈ P, gram (fun i => e i z) d) (gm : ∀ z ∈ P, gram (fun i a => velocity e (materialCoords c) i a z) (fun _ => 1)) {y : V} (hy : y ∈ P) (u : Vec 4) (ker : motionColumns d (state17 e (measured e d) y) u = 0) : commonMotion c d e y (spatialPart e y u) (u 3)`
- [`Ericksen.Frame.discrepancy_direction`](../../lean/Ericksen/AffineTransport.lean#L135) · AffineTransport.lean, line 135 · §16.1 (p. 50); §16.2 (p. 51); §G.2 (p. 116); Lemma G.1 (p. 117)
  `theorem discrepancy_direction (h : SmoothSystem P e x d) (cn : frameConnection P e x d) {y : V} (hy : y ∈ P) (A : V →L[ℝ] V) (b : V) (γ : ℝ) (i : Fin 3) : let Z := discrepancy e (state17 e x) A b γ fderiv ℝ Z y (e i y) = errorRhs d e (state17 e x) i y (Z y)`
- [`Ericksen.Frame.variation_transport`](../../lean/Ericksen/FrameTransport.lean#L122) · FrameTransport.lean, line 122 · §16.1 (p. 50); §16.2 (p. 51); §G.2 (p. 116); Lemma G.1 (p. 117)
  `theorem variation_transport (h : SmoothSystem P e x d) {y : V} (hy : y ∈ P) (Y : V → V) (dy : DifferentiableAt ℝ Y y) (γ : ℝ) (i : Fin 3) (parallel : bracket (e i) Y y = γ • e i y) (j : Fin 17) : along (e i) (fun z => variation (state17 e x) Y γ z j) y = fderiv ℝ (fun s => determining d i s j) (state17 e x y) (variation (state17 e x) Y γ y)`
- [`Ericksen.Frame.kernel_curve`](../../lean/Ericksen/KernelCurve.lean#L86) · KernelCurve.lean, line 86 · §16.1 (p. 50); §16.2 (p. 51); §G.2 (p. 116); Lemma G.1 (p. 117)
  `theorem kernel_curve (h : SmoothSystem P e x d) {y : V} (hy : y ∈ P) (v : V) (γ : ℝ) (initial : reading (state17 e x) γ y v = 0) (i : Fin 3) : ∃ p : ℝ → V × V, p 0 = (y,v) ∧ ∀ᶠ t in 𝓝 (0 : ℝ), (p t).1 ∈ P ∧ HasDerivAt p (liftField (e i) γ (p t)) t ∧ reading (state17 e x) γ (p t).1 (p t).2 = 0`
- [`Ericksen.RealRank.homogeneous_germ`](../../lean/Ericksen/GermUniqueness.lean#L14) · GermUniqueness.lean, line 14 · §16.1 (p. 50); §16.2 (p. 51); §G.2 (p. 116); Lemma G.1 (p. 117)
  `theorem homogeneous_germ (P : Set V) (y : V) (nearP : P ∈ 𝓝 y) (Z : V → H) (G : (V × V) × H → H) (initial : Z y = 0) (dz : ∀ z ∈ P, DifferentiableAt ℝ Z z) (law : ∀ z ∈ P, ∀ w, fderiv ℝ Z z w = G ((z,w),Z z)) (zero : ∀ z ∈ P, ∀ w, G ((z,w),0) = 0) (reg : ContDiffAt ℝ 1 G ((y,0),0)) : ∀ᶠ z in 𝓝 y, Z z = 0`
- [`Ericksen.Frame.actual_paired_generators`](../../lean/Ericksen/PairedGenerators.lean#L118) · PairedGenerators.lean, line 118 · §16.1 (p. 50); §16.2 (p. 51); §G.2 (p. 116); Lemma G.1 (p. 117); §6.3 (p. 18)
  `theorem actual_paired_generators (c : Chart) (inc : incompressible c) (d : Vec 3) (positive : ∀ i, 0 < d i) (distinct : Function.Injective d) (fixed : ∀ᶠ y in 𝓝 (c.place c.base).coords, ∃ U : Mat, U.transpose*U=1 ∧ spatialB c y = BlockStress.conjugate U (diagonal d)) : ∃ U : V → Mat, near c.target (c.place c.base).coords fun z => (U z).det = 1 ∧ (U z).transpose*U z=1 ∧ spatialB c z = BlockStress.conjugate (U z) (diagonal d) ∧ (∀ i j, ContDiffAt ℝ ∞ (fun y => U y i j) z) ∧ let e := eigenFrame d U let s := state17 e (measured e d) z (∀ u : Vec 4, motionColumns d s u = 0 → pairedMotion c z (spatialPart e z u) (u 3)) ∧ (DimensionBound d → s ≠ 0 → ∃ v : V, v ≠ 0 ∧ ∃ γ : ℝ, pairedMotion c z v γ)`
- [`Ericksen.Frame.actual_prescribed_similarity`](../../lean/Ericksen/CommonSimilarity.lean#L84) · CommonSimilarity.lean, line 84 · §16.1 (p. 50); §16.2 (p. 51); §G.2 (p. 116); Lemma G.1 (p. 117)
  `theorem actual_prescribed_similarity (c : Chart) (inc : incompressible c) (d : Vec 3) (positive : ∀ i, 0 < d i) (distinct : Function.Injective d) (fixed : ∀ᶠ y in 𝓝 (c.place c.base).coords, ∃ U : Mat, U.transpose*U=1 ∧ spatialB c y = BlockStress.conjugate U (diagonal d)) : ∃ U : V → Mat, near c.target (c.place c.base).coords fun z => (U z).det = 1 ∧ (U z).transpose*U z=1 ∧ spatialB c z = BlockStress.conjugate (U z) (diagonal d) ∧ (∀ i j, ContDiffAt ℝ ∞ (fun y => U y i j) z) ∧ let e := eigenFrame d U let s := state17 e (measured e d) z (∀ u : Vec 4, motionColumns d s u = 0 → commonMotion c d e z (spatialPart e z u) (u 3)) ∧ (DimensionBound d → ∃ u : Vec 4, u ≠ 0 ∧ motionColumns d s u = 0) ∧ (∀ u : Vec 4, s ≠ 0 → u ≠ 0 → motionColumns d s u = 0 → spatialPart e z u ≠ 0)`

## A25 · A motion has two Euclidean descriptions

H.2–4, pp. 122–127 · Case partition

**Same argument.** Both retain the two pressure slopes and use a second commuting motion to exclude varying tilt.

**Formal scope.** Lean proves that a matched translation pair loses twist. It does not assume that every common motion is a translation.

- [`Ericksen.Plane.CylinderModes.paired_translations_zero_twist`](../../lean/Ericksen/PairedTranslationTwist.lean#L45) · PairedTranslationTwist.lean, line 45 · §H.3.1 (p. 124)
  `theorem paired_translations_zero_twist {d : V} (f : BasedFrame d) (inj : Function.Injective d) (u v : V) (nu : u≠0) (nv : v≠0) (push : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x u=v) : ∃ i,principalTwist f.axes i f.point=0`
- [`Ericksen.OrbitPair.nonprincipal_translation_affine`](../../lean/Ericksen/NonprincipalTranslation.lean#L64) · NonprincipalTranslation.lean, line 64 · Lemma H.S3 (p. 126)
  `theorem nonprincipal_translation_affine (c : Chart) (inc : incompressible c) (u v : V) (L B : ℝ) (nu : u≠0) (nv : v≠0) (push : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x u=v) (fixed : ∀ᶠ x in 𝓝 c.base.coords,tracePair (pullMetric (placed c) x)=![L,B]) (nonprincipal : ¬principalSource c c.base.coords u) : affinePositive c`
- [`Ericksen.OrbitPair.commuting_pair_rigidity`](../../lean/Ericksen/CommutingPairRigidity.lean#L52) · CommutingPairRigidity.lean, line 52 · Proposition H.S1 (p. 122); Lemma H.S3 (p. 126)
  `theorem commuting_pair_rigidity (c : Chart) (d : Vec 3) (inc : incompressible c) (spec : ∀ᶠ x in 𝓝 c.base.coords,∃ O : Mat,O.transpose*O=1 ∧ pullMetric (placed c) x=BlockStress.conjugate O (diagonal d)) (v : V) (nv : v≠0) (ax : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (basisVector 2)=v) (K : V → V) (ind : ∀ t : ℝ,K c.base.coords≠t • basisVector 2) (law : ∀ᶠ x in 𝓝 c.base.coords,DifferentiableAt ℝ K x ∧ bracket axial K x=0 ∧ rate (fderiv ℝ K x) 0 ∧ kills (fun y u w => pulledMetric c ⟨y⟩ u w) K x) : affinePositive c ∨ principalSource c c.base.coords (basisVector 2)`
- [`Ericksen.Tilt.leading_independent_of_pressures`](../../lean/Ericksen/PhysicalTiltKilling.lean#L26) · PhysicalTiltKilling.lean, line 26 · Lemma H.S3 (p. 126); §H.3 (p. 124)
  `theorem leading_independent_of_pressures (s : Profiles) (P Q z : ℝ) : (({s with P,Q} : Profiles).jet z).leading=(s.jet z).leading := rfl`
- [`Ericksen.Tilt.AdaptedTranslation.common_killing`](../../lean/Ericksen/PhysicalTiltKilling.lean#L31) · PhysicalTiltKilling.lean, line 31 · Lemma H.S3 (p. 126); §H.3 (p. 124)
  `theorem AdaptedTranslation.common_killing {c : Chart} {s : Profiles} (h : AdaptedTranslation c s) (inc : incompressible c) (v : V) (push : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (basisVector 2)=v) (speed : (along (normal h.θ) h.τ c.base.coords)^2+(along (tangent h.θ) h.τ c.base.coords)^2≠0) (good : ∀ᶠ x in 𝓝 c.base.coords,(s.jet (h.τ x)).leading≠0) : ∃ K : V → V, ∀ᶠ x in 𝓝 c.base.coords,DifferentiableAt ℝ K x ∧ along K h.τ x=0 ∧ bracket axial K x=0 ∧ (∀ a : ℝ,K x≠a • axial x) ∧ rate (fderiv ℝ K x) 0 ∧ kills (fun z v w => pulledMetric c ⟨z⟩ v w) K x`
- [`Ericksen.OrbitPair.measured_varying_tilt_exclusion`](../../lean/Ericksen/VaryingTiltExclusion.lean#L92) · VaryingTiltExclusion.lean, line 92 · Lemma H.S3 (p. 126)
  `theorem measured_varying_tilt_exclusion (c : Chart) (inc : incompressible c) (v : V) (L B : ℝ) (θ τ : V → ℝ) (hv : dot v v≠0) (push : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (basisVector 2)=v) (fixed : ∀ᶠ x in 𝓝 c.base.coords,tracePair (pullMetric (placed c) x)=![L,B]) (smooth : ∀ᶠ x in 𝓝 c.base.coords,ContDiffAt ℝ 2 θ x ∧ ContDiffAt ℝ 2 τ x) (gradient : ∀ᶠ x in 𝓝 c.base.coords,∀ w : V,fderiv ℝ (normalizedShear c v) x w=dot (τ x • normal θ x) w) (nz : τ c.base.coords≠0) (speed : (along (normal θ) τ c.base.coords)^2+(along (tangent θ) τ c.base.coords)^2≠0) (mixed : measuredBlock (pullMetric (placed c)) θ c.base.coords 0 1≠0) (turn : let k := dot v v; let b : SpectralEnd := ⟨k,B-k⁻¹-k*(L-k),L-k⟩; deriv b.mixedSquare (τ c.base.coords)≠0) : False`

## A26 · Blowing up a large bracket

H.2.2 and H.5, pp. 123, 127–128 · Topology of the limit

**Same argument.** Both rescale a large bracket, obtain nonzero translations, and use nonaffinity to force a principal direction.

**Formal scope.** Lean obtains a realized local tangent with analytic extensions. Convergence of jets alone would be insufficient.

- [`Ericksen.Frame.high_bracket_translation_tangent`](../../lean/Ericksen/HighBracketTangent.lean#L10) · HighBracketTangent.lean, line 10 · §H.2.2 (p. 123); Proposition H.S2 (p. 124); Lemma H.S3 (p. 126)
  `theorem high_bracket_translation_tangent (d : Vec 3) (iso : IsolatedBrackets d) (pos : ∀ i, 0<d i) (inj : Function.Injective d) : Nonempty (RulerBox d) ∧ ∀ (box : RulerBox d) (g : ℕ → BasedFrame d), (∀ n, brackets (g n).state≠0) → Tendsto (fun n => ‖brackets (g n).state‖) atTop atTop → ∀ (s t : Generator 0) (ε B : ℝ), 0<ε → (∀ n, ‖s.field (inverseCoord (g n).chart (g n).point)‖∈Icc ε B ∧ ‖t.field (g n).point‖∈Icc ε B) → (∀ n, ∀ᶠ x in 𝓝 (g n).chart.base.coords, fderiv ℝ (Ericksen.Phase.placed (g n).chart) x (s.field x)= t.field (Ericksen.Phase.placed (g n).chart x)) → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ b∈basedData d, ∃ u v : V, u≠0 ∧ v≠0 ∧ Tendsto (fun n => (g (φ n)).initial) atTop (𝓝 b) ∧ Tendsto (fun n => s.field (inverseCoord (g (φ n)).chart (g (φ n)).point)) atTop (𝓝 u) ∧ Tendsto (fun n => t.field (g (φ n)).point) atTop (𝓝 v) ∧ (∀ w, Tendsto (fun n => cartesianWord w (g (φ n)).readings 0) atTop (𝓝 (rulerWord d w b))) ∧ TendstoUniformlyOn (fun n => rayEndpoint box.flow (g (φ n)).initial) (rayEndpoint box.flow b) atTop (closedBall 0 box.flow.time) ∧ ∀ a : ∀ n, AnalyticRulerExtension box (g (φ n)), let T := rayEndpoint box.flow b T 0=b ∧ (∀ w, TendstoUniformlyOn (fun n => cartesianWord w (a n).map) (cartesianWord w T) atTop box.domain) ∧ (∀ x∈box.domain, fderiv ℝ (inverseProjection ∘ T) x v=u) ∧ (∀ᶠ x in 𝓝 (0:V), ∀ L : V →L[ℝ] V, ∀ c : V, ¬ inverseProjection ∘ T =ᶠ[𝓝 x] fun z => L z+c)`
- [`Ericksen.Plane.high_bracket_log_cylinder`](../../lean/Ericksen/TangentLogCylinder.lean#L31) · TangentLogCylinder.lean, line 31 · §F.5 (p. 109); §H.4 (p. 126)
  `theorem high_bracket_log_cylinder (d : Vec 3) (iso : IsolatedBrackets d) (positive : ∀ i,0<d i) (distinct : Function.Injective d) : ∃ box : RulerBox d,∀ g : ℕ → BasedFrame d, (∀ n,brackets (g n).state≠0) → Tendsto (fun n => ‖brackets (g n).state‖) atTop atTop → ∀ (s t : Generator 0) (ε B : ℝ),0<ε → (∀ n,‖s.field (inverseCoord (g n).chart (g n).point)‖∈Icc ε B ∧ ‖t.field (g n).point‖∈Icc ε B) → (∀ n,∀ᶠ x in 𝓝 (g n).chart.base.coords,fderiv ℝ (placed (g n).chart) x (s.field x)= t.field (placed (g n).chart x)) → ∃ q : AnalyticTranslationTangent box g s t,∀ y∈box.domain, ∃ a : TranslationChartAt d (rayEndpoint box.flow q.base) box.domain q.u q.v y, ∃ (A M K E R₀ : ℝ) (hA : 0<A) (hR : 0<R₀) (vol : A^2*M*E=1), listedFamily a.frame.chart (.logCylinder A M K E R₀ hA hR vol)`
- [`Ericksen.Plane.uniform_analytic_inverse_ball`](../../lean/Ericksen/PhysicalInverseGerms.lean#L100) · PhysicalInverseGerms.lean, line 100 · §H.5.2 (p. 128)
  `theorem uniform_analytic_inverse_ball (d : Vec 3) (iso : IsolatedBrackets d) (pos : ∀ i,0<d i) (inj : Function.Injective d) (M : ℝ) (hm : 0≤M) : ∃ r>0, ∀ g : BasedFrame d, ‖brackets g.state‖≤M → ∃ F : V → V, AnalyticOnNhd ℝ F (ball g.point r) ∧ F =ᶠ[𝓝 g.point] inverseCoord g.chart ∧ ∀ y∈ball g.point r,(jac F y).det=1`
- [`Ericksen.Frame.translation_blowup`](../../lean/Ericksen/TranslationBlowup.lean#L88) · TranslationBlowup.lean, line 88 · §H.2.2 (p. 123); Proposition H.S2 (p. 124); Lemma H.S3 (p. 126)
  `theorem translation_blowup {d} (box : RulerBox d) (pos : ∀ i, 0<d i) (inj : Function.Injective d) (g : ℕ → BasedFrame d) (nz : ∀ n, brackets (g n).state≠0) (high : Tendsto (fun n => ‖brackets (g n).state‖) atTop atTop) (a : ∀ n, AnalyticRulerExtension box (g n)) {b : RulerData} (hb : b∈basedData d) (lim : Tendsto (fun n => (g n).initial) atTop (𝓝 b)) (s t : Generator 0) {u v : V} (su : Tendsto (fun n => s.field (inverseCoord (g n).chart (g n).point)) atTop (𝓝 u)) (tv : Tendsto (fun n => t.field (g n).point) atTop (𝓝 v)) (matchG : ∀ n, ∀ᶠ x in 𝓝 (g n).chart.base.coords, fderiv ℝ (Ericksen.Phase.placed (g n).chart) x (s.field x)= t.field (Ericksen.Phase.placed (g n).chart x)) : ∀ x∈box.domain, fderiv ℝ (inverseProjection ∘ rayEndpoint box.flow b) x v=u`
- [`Ericksen.Frame.nonaffine_ruler_limit`](../../lean/Ericksen/NonaffineTangent.lean#L120) · NonaffineTangent.lean, line 120 · §H.2.2 (p. 123); Proposition H.S2 (p. 124); Lemma H.S3 (p. 126)
  `theorem nonaffine_ruler_limit {d} (box : RulerBox d) (pos : ∀ i, 0<d i) (inj : Function.Injective d) (g : ℕ → BasedFrame d) (nz : ∀ n, brackets (g n).state≠0) (a : ∀ n, AnalyticRulerExtension box (g n)) {b : RulerData} (hb : b∈basedData d) (lim : Tendsto (fun n => (g n).initial) atTop (𝓝 b)) : ∀ᶠ x in 𝓝 (0:V), ∀ L : V →L[ℝ] V, ∀ c : V, ¬ inverseProjection ∘ rayEndpoint box.flow b =ᶠ[𝓝 x] fun z => L z+c`

## A27 · Why the continuation uses circles

H.1 and H.5, pp. 119, 127–129 · A uniform estimate

**Same argument.** Both transfer the sign at a stationary point to a uniform bound on moving circles and then extend over collars.

**Formal scope.** Lean supplies the local estimates and coherent continuation with the band and motion data fixed.

- [`Ericksen.Phase.cylindrical_phase`](../../lean/Ericksen/CylindricalPhase.lean#L191) · CylindricalPhase.lean, line 191 · Appendix H (p. 118); §H.1 (p. 119); Lemma H.1 (p. 120)
  `theorem cylindrical_phase (c : Cylinder) (q : ℕ → Zoom) (rc : c.Regular) (lim : ChartLimits c q) : Tendsto (fun n => (q n).m c.base^2/(q n).δ) atTop atTop ∧ c.lo<c.axial ∧ c.axial<c.hi ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ e : P, ‖e‖=1 ∧ quad (inverseForm c.pencil) e=0 ∧ C2Converges (fun n => (q (φ n)).phase c.base) (fun _ => e) c.patch`
- [`Ericksen.Plane.closed_circle_bracket_bound`](../../lean/Ericksen/ClosedCircleBound.lean#L27) · ClosedCircleBound.lean, line 27 · §H.5.1 (p. 127)
  `theorem closed_circle_bracket_bound (d : Vec 3) (iso : IsolatedBrackets d) (pos : ∀ i,0<d i) (inj : Function.Injective d) (c : CircleData) : ∃ M : ℝ,0<M ∧ ∀ a : CircleReadings d c.toCircleGeometry c.Admissible,∀ x,a.bracket x<M`
- [`Ericksen.Plane.uniform_translated_circle_collar`](../../lean/Ericksen/TranslatedCircleCollars.lean#L91) · TranslatedCircleCollars.lean, line 91 · §H.5.2 (p. 128)
  `theorem uniform_translated_circle_collar (d : Vec 3) (iso : IsolatedBrackets d) (pos : ∀ i,0<d i) (inj : Function.Injective d) (c : CircleGeometry) (e : V ≃L[ℝ] V) : ∃ w>0,∀ (o : V) (a : CircleReadings d c) (f : meridianCenters e c.radius o → BasedFrame d) (old : V → V), (∀ j,(f j).point=j.val ∧ c.Realized (f j) ∧ (∃ t, ‖brackets (f j).state‖=a.bracket t) ∧ inverseCoord (f j).chart =ᶠ[𝓝 j.val] old) → ∃ H : V → V,AnalyticOnNhd ℝ H (meridianCollar e c.radius w o) ∧ (∀ y∈meridianCenters e c.radius o,H =ᶠ[𝓝 y] old) ∧ (∀ y∈meridianCollar e c.radius w o,orbitRadiusSq c.target c.axisPoint y∈Icc (c.minRadius^2) (c.maxRadius^2) → ∃ h : BasedFrame d,h.point=y ∧ c.Realized h ∧ inverseCoord h.chart =ᶠ[𝓝 y] H) ∧ ∀ b : V,dist b o<w/2 → meridianCollar e c.radius (w/2) b⊆meridianCollar e c.radius w o`
- [`Ericksen.Phase.compact_C2`](../../lean/Ericksen/PhaseCompact.lean#L120) · PhaseCompact.lean, line 120 · Appendix H (p. 118); §H.1 (p. 119); Lemma H.1 (p. 120)
  `theorem compact_C2 (b : ℕ → P → P) (p : P) (R A : ℝ) (hR : 0<R) (K : ℝ≥0) (bound : ∀ n, JetBounds (b n) p R A K) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : P → P, (∀ z ∈ ball p R, ContDiffAt ℝ 2 g z) ∧ C2Converges (fun n => b (φ n)) g (ball p R)`
- [`Ericksen.Plane.ScrewExterior.moving_circle_test`](../../lean/Ericksen/MovingCircleTest.lean#L58) · MovingCircleTest.lean, line 58 · §H.9.2 (p. 143)
  `theorem moving_circle_test (d : Vec 3) (iso : IsolatedBrackets d) (pos : ∀ i,0<d i) (inj : Function.Injective d) (g : ℕ → BasedFrame d) (nz : ∀ n,brackets (g n).state≠0) (high : Tendsto (fun n => ‖brackets (g n).state‖) atTop atTop) (s t : MovingMotion) (u v : V) (nu : u≠0) (nv : v≠0) (acc : s.nominal.rotation u≠0) (su : Tendsto (fun n=>(s.motion n).field (inverseCoord (g n).chart (g n).point)) atTop (𝓝 u)) (tv : Tendsto (fun n=>(t.motion n).field (g n).point) atTop (𝓝 v)) (push : ∀ n,forwardMatch (g n) (s.motion n) (t.motion n)) (band : MovingRadialBand t (fun n=>(g n).point)) (plus minus : ℝ) (sp : ∀ n,forceSlope (placed (g n).chart) (s.motion n) (g n).chart.base.coords=plus) (tp : ∀ n,forceSlope (inverseCoord (g n).chart) (t.motion n) (g n).point=minus) (R : ℝ) (pr : 0<R) (θ : ℕ → ℝ) : ∃ ι : ℕ → ℕ,StrictMono ι ∧ let F n:=circleReciprocal (g (ι n)) (s.motion (ι n)) (t.motion (ι n)) (band.center (ι n)) R (θ (ι n)) Tendsto (fun n => F n 0) atTop atTop ∧ Tendsto (fun n => ‖brackets (g (ι n)).state‖*(F n 0)⁻¹^2) atTop atTop ∧ ((∀ᶠ n in atTop,deriv (F n) 0=0) → ∀ᶠ n in atTop,0<deriv (deriv (F n)) 0)`
- [`Ericksen.Plane.glue_centered_balls`](../../lean/Ericksen/CenteredBallGluing.lean#L21) · CenteredBallGluing.lean, line 21 · §H.5.2 (p. 128)
  `theorem glue_centered_balls {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C U : Set V} {r : ℝ} (pr : 0<r) (F : V → V → E) (old : V → E) (an : ∀ c∈C,AnalyticOnNhd ℝ (F c) (ball c r)) (seed : ∀ c∈C,F c =ᶠ[𝓝 c] old) (op : IsOpen U) (π : V → V) (cont : ContinuousOn π U) (centers : MapsTo π U C) (tube : ∀ y∈U,y∈ball (π y) r) : let H`
- [`Ericksen.Plane.CylinderModes.fully_twisting_requires_two_pitches`](../../lean/Ericksen/EuclideanKillingExclusion.lean#L27) · EuclideanKillingExclusion.lean, line 27 · §H.9.6 (p. 145)
  `theorem fully_twisting_requires_two_pitches {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d) (bound : DimensionBound d) (s t : Generator 0) (nz : s.spin≠0 ∨ s.translation≠0) (push : forwardMatch f s t) (all : ∀ i,principalTwist f.axes i f.point≠0) : s.spin≠0 ∧ t.spin≠0 ∧ 0<pitchSquare s ∧ 0<pitchSquare t ∧ pitchSquare t / pitchSquare s∈Icc (Finset.univ.inf' Finset.univ_nonempty d) (Finset.univ.sup' Finset.univ_nonempty d)`

## A28 · Why a five-dimensional equation appears

H.6, pp. 130–133 · Measure and uniqueness

**Translation.** The five-dimensional lift incorporates precisely the radial weight of the paper's phase equation.

**Formal scope.** Lean derives equality of phase differentials for the same mobility and source. Phases may differ by a constant.

- [`Ericksen.Plane.RadialLift.global_phase_unique_at_common_source`](../../lean/Ericksen/GlobalPhaseUniqueness.lean#L11) · GlobalPhaseUniqueness.lean, line 11 · §H.6.5 (p. 132)
  `theorem global_phase_unique_at_common_source {A : P → Fin 2 → Fin 2 → ℝ} {ψ φ : P → ℝ} {H C D lo : ℝ} (hH : 0 ≤ H) (hC : 0 ≤ C) (hD : 0 ≤ D) (hlo : 0 < lo) (ha : ∀ i j, ContDiffOn ℝ 1 (fun y => A y i j) {y | 0 < y 0}) (sa : ∀ y : P, 0 < y 0 → ∀ i j, A y i j = A y j i ∧ |A y i j| ≤ H) (ell : ∀ y : P, 0 < y 0 → ∀ v : P, lo*(∑ i, v i^2) ≤ ∑ i, ∑ j, v i*A y i j*v j) (hψ : ContDiffOn ℝ 2 ψ {y | 0 < y 0}) (hφ : ContDiffOn ℝ 2 φ {y | 0 < y 0}) (gψ : halfPlaneGradientBound ψ C) (gφ : halfPlaneGradientBound φ D) (same : ∀ y : P, 0 < y 0 → weightedFluxDivergence A ψ y = weightedFluxDivergence A φ y) : (∃ b : ℝ, EqOn (ψ-φ) (fun _ => b) {y | 0 < y 0}) ∧ ∀ y : P, 0 < y 0 → fderiv ℝ ψ y = fderiv ℝ φ y`
- [`Ericksen.Plane.RadialLift.global_lift_ae_constant_of_energy_family`](../../lean/Ericksen/GlobalRangeLiouville.lean#L82) · GlobalRangeLiouville.lean, line 82 · §H.6.2 (p. 130)
  `theorem global_lift_ae_constant_of_energy_family {Law : (P → Fin 2 → Fin 2 → ℝ) → (P → ℝ) → ℝ → ℝ → Prop} [MeridianEnergyFamily Law] {A ψ H C} (h : Law A ψ H C) {lo : ℝ} (hlo : 0 < lo) (sym : ∀ y : P, 0 < y 0 → ∀ i j, A y i j = A y j i) (lower : ∀ y : P, 0 < y 0 → ∀ v : P, lo*(∑ i, v i^2) ≤ ∑ i, ∑ j, v i*A y i j*v j) : ∃ a : ℝ, scalarLift ψ =ᵐ[volume] fun _ => a`
- [`Ericksen.Plane.RadialLift.flux_divergence`](../../lean/Ericksen/WeightedRadialLift.lean#L58) · WeightedRadialLift.lean, line 58 · §H.6.2 (p. 130)
  `theorem flux_divergence (F G : P → ℝ) (x : X) (z : ℝ) (hr : 0 < radius x) (dF : DifferentiableAt ℝ F ![radius x,z]) (dG : DifferentiableAt ℝ G ![radius x,z]) : cartesianDiv (flux F G) x z = fderiv ℝ F ![radius x,z] (basisVector 0) + 3 * F ![radius x,z] / radius x + fderiv ℝ G ![radius x,z] (basisVector 1)`
- [`Ericksen.Plane.RadialLift.nonconstant_phase_slope_interval`](../../lean/Ericksen/GlobalSlopeBounds.lean#L48) · GlobalSlopeBounds.lean, line 48 · §H.6.3 (p. 131)
  `theorem nonconstant_phase_slope_interval {A B : P → Fin 2 → Fin 2 → ℝ} {ψ : P → ℝ} {H J C lo d₁ d₃ kPlus kMinus : ℝ} (hH : 0 ≤ H) (hJ : 0 ≤ J) (hC : 0 ≤ C) (hlo : 0 < lo) (hd : 0 < d₁) (ha : ∀ i j, ContDiffOn ℝ 1 (fun y => A y i j) {y | 0 < y 0}) (hb : ∀ i j, ContDiffOn ℝ 1 (fun y => B y i j) {y | 0 < y 0}) (sa : ∀ y : P, 0 < y 0 → ∀ i j, A y i j = A y j i ∧ |A y i j| ≤ H) (sb : ∀ y : P, 0 < y 0 → ∀ i j, B y i j = B y j i ∧ |B y i j| ≤ J) (reg : ContDiffOn ℝ 2 ψ {y | 0 < y 0}) (grad : halfPlaneGradientBound ψ C) (ell : ∀ y : P, 0 < y 0 → ∀ v : P, lo*(∑ i, v i^2) ≤ quotientForm A y v) (spectral : ∀ y : P, 0 < y 0 → ∀ v : P, d₁*quotientForm A y v ≤ quotientForm B y v ∧ quotientForm B y v ≤ d₃*quotientForm A y v) (forward : ∀ y : P, 0 < y 0 → weightedFluxDivergence A ψ y = kPlus*y 0) (inverse : ∀ y : P, 0 < y 0 → weightedFluxDivergence B ψ y = -kMinus*y 0) (nonconstant : ¬ ∃ b : ℝ, EqOn ψ (fun _ => b) {y | 0 < y 0}) : kPlus ≠ 0 ∧ kMinus ≠ 0 ∧ kPlus*kMinus < 0 ∧ -kMinus/kPlus ∈ Icc d₁ d₃`
- [`Ericksen.Plane.Meridian.dependent_speed_log_profile`](../../lean/Ericksen/MeridionalLogPhase.lean#L77) · MeridionalLogPhase.lean, line 77 · §H.6.6 (p. 133)
  `theorem dependent_speed_log_profile {R Z ψ : P → ℝ} {G T κ B C k : ℝ} (g : G ≠ 0) (t : 0 < T) (hC : 0 ≤ C) (rr : AnalyticOnNhd ℝ R {y | 0 < y 0}) (rz : DifferentiableOn ℝ Z {y | 0 < y 0}) (pos : ∀ y : P, 0 < y 0 → 0 < R y) (axis : Tendsto (fun r : ℝ => R ![r,0]) (𝓝[>] (0 : ℝ)) (𝓝 0)) (bound : ∀ y : P, 0 < y 0 → |partial₂ 0 Z y| ≤ B) (area : ∀ y : P, 0 < y 0 → κ*R y*(partial₂ 0 R y*partial₂ 1 Z y-partial₂ 1 R y*partial₂ 0 Z y) = y 0) {x : P} (hx : 0 < x 0) (patch : ∀ᶠ y in 𝓝 x, orbitSpeedJacobian G T R y = 0) (reg : ContDiffOn ℝ 2 ψ {y | 0 < y 0}) (grad : halfPlaneGradientBound ψ C) (source : ∀ y : P, 0 < y 0 → weightedFluxDivergence (scalarQuotientMobility (fun q => T*(R q)^2/(q 0)^2)) ψ y = k*y 0) : ∃ a b : ℝ, 0 < a ∧ b ≠ 0 ∧ κ*a^2*b = 1 ∧ ∀ (r z : ℝ), 0 < r → R ![r,z] = a*r ∧ Z ![r,z] = b*z+Z ![r,0] ∧ ψ ![r,z] = (k/(2*(T*a^2)))*Real.log r+ψ ![1,0]`

## A29 · Finding a cylinder and returning from it

H.7–8, pp. 133–142 · Two implications

**Scope.** Both seek a cylinder in the closure and then return to the mark. Lean tests perturbations in the tangent space of the equations.

**Formal scope.** Lean separates realization from the local return, which uses the spectral dimension bound.

- [`Ericksen.Plane.cylinder_from_compact_meridian_family`](../../lean/Ericksen/CompactMeridianCylinder.lean#L22) · CompactMeridianCylinder.lean, line 22 · §H.7.5 (p. 136)
  `theorem cylinder_from_compact_meridian_family (d : V) (g : P → BasedFrame d) (u : P → V) (s t : Generator 0) (k l : ℝ) (pos : ∀ i,0<d i) (inj : Function.Injective d) (ns : s.spin≠0) (nt : t.spin≠0) (ps : dot s.spin s.translation=0) (pt : dot t.spin t.translation=0) (slope : k≠0 ∨ l≠0) (input : ∀ y : P,0<y 0 → let f:=g y (∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (s.field x)=t.field (placed f.chart x)) ∧ squareSum (u y)=(y 0)^2*dot s.spin s.spin ∧ forceSlope (placed f.chart) s f.chart.base.coords=k ∧ forceSlope (inverseCoord f.chart) t f.point=l) (agree : ∀ y : P,0<y 0 → MeridianChartAgreement (g y) (fun q => (g q).state) u s t y) (bound : DimensionBound d) (iso : IsolatedBrackets d) (circle : CircleGeometry) (circles : ∀ y : P, 0 < y 0 → ∃ (b : CircleReadings d circle) (v : ℝ), b.bracket v = ‖brackets (dilation (y 0) (g y).state)‖) : ∃ z ∈ closure (rotationReading (fun q => (g q).state) u '' {y | 0 < y 0}), realizedAngularCylinder d s t k l z`
- [`Ericksen.Plane.CylinderModes.local_bounded_pure_rotation_cylinder`](../../lean/Ericksen/PhysicalRotationQuotient.lean#L56) · PhysicalRotationQuotient.lean, line 56 · §H.8.7 (p. 142)
  `theorem local_bounded_pure_rotation_cylinder {d : V} (m : RotationMark d) (bound : DimensionBound d) : Nonempty (MarkedCylinder m.frame.chart)`
- [`Ericksen.Plane.CylinderModes.bounded_rotation_all_twists_vanish`](../../lean/Ericksen/PhysicalRotationQuotient.lean#L62) · PhysicalRotationQuotient.lean, line 62 · §H.8.7 (p. 142)
  `theorem bounded_rotation_all_twists_vanish {d : V} (m : RotationMark d) (bound : DimensionBound d) : ∀ᶠ y in 𝓝 m.frame.point,∀ i,principalTwist m.frame.axes i y=0`
- [`Ericksen.Plane.CylinderModes.prescribed_spin_compact`](../../lean/Ericksen/CompactSpinMeridian.lean#L52) · CompactSpinMeridian.lean, line 52 · §H.7.1 (p. 134)
  `theorem prescribed_spin_compact {d S T : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) (ns : S≠0) (nt : T≠0) (k l : ℝ) : IsCompact (prescribedSpinMarks d S T k l)`
- [`Ericksen.Plane.compact_meridian_ambient_flow`](../../lean/Ericksen/CompactMeridianFlow.lean#L38) · CompactMeridianFlow.lean, line 38 · §H.7.3 (p. 135)
  `theorem compact_meridian_ambient_flow [FiniteDimensional ℝ E] (Ξ : OrbitPlane → E) (V : E → E) (b : Fin 2) (compact : IsCompact (closure (Ξ '' {y | 0 < y 0}))) (reg : ContDiff ℝ ∞ V) (sm : DifferentiableOn ℝ Ξ {y | 0 < y 0}) (push : ∀ y, 0 < y 0 → fderiv ℝ Ξ y (meridianInputField b y) = V (Ξ y)) : Nonempty (MeridianAmbientFlow (closure (Ξ '' {y | 0 < y 0})) V)`

## A30 · Why both pitches must survive the limit

H.9, pp. 142–147 · Nonlinear return

**Translation.** A factored cubic for the radial operator encodes the same three linear rates. Both proofs still need nonlinear control.

**Formal scope.** Lean obtains exact height independence from a uniform band limit under the tangent hypotheses.

- [`Ericksen.Plane.CylinderModes.radial_split_iff_cubic`](../../lean/Ericksen/ScrewRadialCubic.lean#L9) · ScrewRadialCubic.lean, line 9 · §H.9.6 (p. 145)
  `theorem radial_split_iff_cubic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : E →L[ℝ] E) : radialSplit A ↔ ∀ u,A (A (A u))=(-2:ℝ) • A (A u)+A u+(2:ℝ) • u`
- [`Ericksen.Plane.CylinderModes.convergent_screw_band_stationary_tail`](../../lean/Ericksen/ConvergentScrewBandRigidity.lean#L11) · ConvergentScrewBandRigidity.lean, line 11 · §H.9.6 (p. 145)
  `theorem convergent_screw_band_stationary_tail {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) {G H k l : ℝ} {z : ℝ → ℝ → E₂₂} {o : E₂₂} (band : coherentScrewBand d G H k l z) (mem : o∈screwLocus d G H k l) (lim : uniformRadialLimit univ z o) (spectral : ∀ rf : screwStateField d G 0 o=0,radialSplit (pitchedOperator pos inj G H k l o 0 rf).toContinuousLinearMap) : ∀ᶠ r in atTop,∀ j : ℝ,z j r=z 0 r`
- [`Ericksen.Plane.CylinderModes.marked_euclidean_killing_exclusion`](../../lean/Ericksen/MarkedKillingClassification.lean#L59) · MarkedKillingClassification.lean, line 59 · Appendix H (p. 118)
  `theorem marked_euclidean_killing_exclusion {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d) (bound : DimensionBound d) (s t : Generator 0) (nz : s.spin≠0 ∨ s.translation≠0) (push : forwardMatch f s t) : ∃ i,principalTwist f.axes i f.point=0`
- [`Ericksen.Plane.CylinderModes.analytic_split_trapped_chart`](../../lean/Ericksen/PitchedPhysicalStableChart.lean#L30) · PitchedPhysicalStableChart.lean, line 30 · §H.9.6 (p. 145)
  `theorem analytic_split_trapped_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] (R : E → E) (ana : AnalyticAt ℝ R 0) (fixed : R 0=0) (A : E →L[ℝ] E) (der : fderiv ℝ R 0=A) (split : radialSplit A) : ∃ (F : stableDomain A → E) (Q : slowSpace A →L[ℝ] slowSpace A →L[ℝ] fastSpace A), AnalyticAt ℝ F 0 ∧ F 0=0 ∧ (∀ v : stableDomain A,fderiv ℝ F 0 v=v.1.val+v.2.val) ∧ trappedRadialLift F R (fun u=>(-u.1,(-2:ℝ) • u.2+Q u.1 u.1))`
- [`Ericksen.Plane.CylinderModes.source_band_converges_to_realized_core`](../../lean/Ericksen/ScrewReferenceTransfer.lean#L29) · ScrewReferenceTransfer.lean, line 29 · §H.9.6 (p. 145)
  `theorem source_band_converges_to_realized_core {d : V} {f : BasedFrame d} {s t : Generator 0} {c : V} {m : PhysicalMeridian s c f.chart.base.coords} {z} (band : basedScrewBand f s t m z) (pos : ∀ i,0<d i) (inj : Function.Injective d) (ss : s.spin≠0) (axis : s.rotation (s.field c)=0) {H k l : ℝ} {v} (mem : v∈actualLocus d (dot s.spin s.spin) H k l) {P₀ : Mat} (ref : readCartesianState d (dot s.spin s.spin) v=unitScrewThirdJet P₀) (hemi : ∀ᶠ r in atTop,∀ j i,0<dotProduct ((screwDirectorReading (dot s.spin s.spin) 1 (z j r)).transpose i) ((directionMatrix (dot s.spin s.spin) v).transpose i)) (jets : uniformRadialLimit univ (fun j r=>screwCartesianJet d (dot s.spin s.spin) 1 (z j r)) (unitScrewThirdJet P₀)) : uniformRadialLimit univ z (Sum.elim v (fun _=>0))`
- [`Ericksen.Plane.CylinderModes.cylinder_of_convergent_based_band`](../../lean/Ericksen/ConvergentScrewBandRigidity.lean#L33) · ConvergentScrewBandRigidity.lean, line 33 · §H.9.6 (p. 145)
  `theorem cylinder_of_convergent_based_band {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d) (s t : Generator 0) (ss : s.spin≠0) (ts : t.spin≠0) {c : V} (axis : s.rotation (s.field c)=0) (m : PhysicalMeridian s c f.chart.base.coords) (motion : forwardMatch f s t) {z} (band : basedScrewBand f s t m z) (o : E₂₂) (mem : o∈screwLocus d (dot s.spin s.spin) (dot t.spin t.spin) (forceSlope (placed f.chart) s f.chart.base.coords) (forceSlope (inverseCoord f.chart) t f.point)) (lim : uniformRadialLimit univ z o) (spectral : ∀ rf : screwStateField d (dot s.spin s.spin) 0 o=0,radialSplit (pitchedOperator pos inj (dot s.spin s.spin) (dot t.spin t.spin) (forceSlope (placed f.chart) s f.chart.base.coords) (forceSlope (inverseCoord f.chart) t f.point) o 0 rf).toContinuousLinearMap) : Nonempty (MarkedCylinder f.chart)`
- [`Ericksen.Plane.CylinderModes.calibrated_cylinder_channels`](../../lean/Ericksen/MarkedKillingClassification.lean#L24) · MarkedKillingClassification.lean, line 24 · §H.9.6 (p. 145)
  `theorem calibrated_cylinder_channels : cylinderChannelTest`

## A31 · What survives after dividing by dilation?

I.1–2, pp. 149–156 · Common similarity

**Same argument.** Both normalize the rate and keep the rotation in the sphere coordinate. A second independent generator supplies a Killing field.

**Formal scope.** The formal pure-dilation exclusion includes critical marks. The author's proposed reorganization is unnecessary.

- [`Ericksen.Plane.Dilation.matched_pure_dilation_exclusion`](../../lean/Ericksen/PureDilationRotationExclusion.lean#L49) · PureDilationRotationExclusion.lean, line 49 · §I.1.3 (p. 154)
  `theorem matched_pure_dilation_exclusion {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d) (bound : DimensionBound d) {k : ℝ} (nk : k≠0) (D J : Generator k) (sd : D.spin=0) (sj : J.spin=0) (push : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (D.field y)=J.field (placed f.chart y)) : ∃ i,principalTwist f.axes i f.point=0`
- [`Ericksen.Plane.CylinderModes.proper_and_killing_lose_twist`](../../lean/Ericksen/IndependentScrewExclusion.lean#L44) · IndependentScrewExclusion.lean, line 44 · §I.1.1 (p. 149)
  `theorem proper_and_killing_lose_twist {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d) (bound : DimensionBound d) {a : ℝ} (D E : Generator a) (rate : a≠0) (s t : Generator 0) (nz : s.spin≠0 ∨ s.translation≠0) (sim : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (D.field x)=E.field (placed f.chart x)) (rot : forwardMatch f s t) : ∃ i,principalTwist f.axes i f.point=0`
- [`Ericksen.Plane.Dilation.twisting_dilations_common_rotation`](../../lean/Ericksen/RankOneTargetRotation.lean#L41) · RankOneTargetRotation.lean, line 41 · §I.1.2 (p. 152)
  `theorem twisting_dilations_common_rotation {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d) {k : ℝ} (nk : k≠0) (D J : Generator k) (sd : D.spin=0) (sj : J.spin=0) (push : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (D.field x)=J.field (placed f.chart x)) (tw : ∃ i,principalTwist f.axes i f.point≠0) : ∃ p q,D.field p=0 ∧ J.field q=0 ∧ ∀ᶠ x in 𝓝 f.chart.base.coords,0<coneRadius p x → 0<coneSpeed (pullMetric (placed f.chart)) p x → ∃ A C : V,A≠0 ∧ C≠0 ∧ (∀ z,bracket D.field (sphereRotation p A).field z=0 ∧ bracket J.field (sphereRotation q C).field z=0) ∧ (∀ᶠ y in 𝓝 x,fderiv ℝ (placed f.chart) y ((sphereRotation p A).field y)=(sphereRotation q C).field (placed f.chart y))`
- [`Ericksen.Plane.Dilation.pure_dilation_affine_at_center`](../../lean/Ericksen/PureDilationRadialTwist.lean#L34) · PureDilationRadialTwist.lean, line 34 · §I.1.2 (p. 152)
  `theorem pure_dilation_affine_at_center (c : Chart) (q : V) (law : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (x-c.base.coords)=placed c x-q) : affinePositive c`
- [`Ericksen.Plane.Dilation.twisting_dilations_transverse_zero`](../../lean/Ericksen/PureDilationRankExclusion.lean#L23) · PureDilationRankExclusion.lean, line 23 · §I.1.2 (p. 152)
  `theorem twisting_dilations_transverse_zero {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d) {k : ℝ} (nk : k≠0) (D J : Generator k) (sd : D.spin=0) (sj : J.spin=0) (push : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (D.field x)=J.field (placed f.chart x)) (tw : ∃ i,principalTwist f.axes i f.point≠0) : ∃ p q,D.field p=0 ∧ J.field q=0 ∧ ∀ᶠ x in 𝓝 f.chart.base.coords,∀ r : ℝ,0<r → ∀ E : Mat,E.transpose*E=1 → x=p+r • E 0 → let T:=pullMetric (placed f.chart);let G:=sphereGram T p r E 0<angularCovector G 0 → angularCovector G 1=0 → gradientSpeedRate (circleGram T p r E 1)=0`

## A32 · The radius equation and its domain

I.2–5, pp. 155–167 · Scalar reduction

**Scope.** The scalar Poisson calculation agrees. Its latitude reduction and the extension of a physical map require separate hypotheses.

**Formal scope.** Lean proves the local Laplacian identity before constancy of the contraction. A scalar extension alone gives no regular cap.

- [`Ericksen.Plane.Dilation.mixed_radius_laplacian`](../../lean/Ericksen/MixedRadiusCurrent.lean#L54) · MixedRadiusCurrent.lean, line 54 · §I.2.3 (p. 156)
  `theorem mixed_radius_laplacian {G : V → V} (p x : V) (Y : Generator 1) (reg : ContDiffAt ℝ 2 G x) (law : ∀ᶠ y in 𝓝 x,fderiv ℝ G y (Y.field y)=G y-p) : shearLaplacian (fun y=>dot (G y-p) (G y-p)) x= 2*(dot (divergence (pullMetric G) x) (Y.field x)+(pullMetric G x).trace)`
- [`Ericksen.Plane.physical_norm_analytic_extension`](../../lean/Ericksen/PhysicalLegendreExtension.lean#L63) · PhysicalLegendreExtension.lean, line 63 · §H.7.6 (p. 137)
  `theorem physical_norm_analytic_extension {d : V} {G : P → P} {k u : ℝ} (hu : u∈Ioo (-1:ℝ) 1) (m : RealizedMeridianMark d G k (unitMeridian u)) : ∃ C A B : ℝ, let N := legendreExtension C A B AnalyticOnNhd ℝ N (Ioo (-1:ℝ) 1) ∧ N =ᶠ[𝓝 u] meridianNormProfile G ∧ ∀ H : ℝ → ℝ,AnalyticOnNhd ℝ H (Ioo (-1:ℝ) 1) → H =ᶠ[𝓝 u] meridianNormProfile G → EqOn H N (Ioo (-1:ℝ) 1)`
- [`Ericksen.Variable.regular_pole_quadratic`](../../lean/Ericksen/PairedPoleRegularity.lean#L12) · PairedPoleRegularity.lean, line 12 · Equation (I.1) (p. 151)
  `theorem regular_pole_quadratic {M : ℝ→ℝ} {e B : ℝ} (pole : e^2=1) (sm : ContDiffAt ℝ 2 M e) (eq : angularNormOperator M =ᶠ[𝓝 e] fun _=>B) : ∃ α δ : ℝ,M =ᶠ[𝓝 e] fun t=>α+δ*t^2`
- [`Ericksen.Plane.rank_one_physical_pole_alternative`](../../lean/Ericksen/PhysicalPoleAlternative.lean#L81) · PhysicalPoleAlternative.lean, line 81 · §H.7.6 (p. 137)
  `theorem rank_one_physical_pole_alternative {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) {G : P → P} {k u : ℝ} (hu : u∈Ioo (-1:ℝ) 1) (b : PhysicalSimilarityPatch d G k (unitMeridian u)) : ∃ C A B : ℝ, let N := legendreExtension C A B N =ᶠ[𝓝 u] meridianNormProfile G ∧ AnalyticOnNhd ℝ N (Ioo (-1:ℝ) 1) ∧ ((∃ l : ℝ,0<l ∧ ∀ t ∈ Ioo (-1:ℝ) 1,l≤N t) → ∃ α γ δ : ℝ,0<α ∧ (∀ t ∈ Ioo (-1:ℝ) 1,N t=α+γ*t^2) ∧ let y`
- [`Ericksen.Variable.analytic_reciprocal_reading`](../../lean/Ericksen/PairedNormClassification.lean#L24) · PairedNormClassification.lean, line 24 · Lemma I.1 (p. 150)
  `theorem analytic_reciprocal_reading {N y : ℝ→ℝ} {x κ A : ℝ} (hx : x∈Ioo (-1:ℝ) 1) (k : κ≠0) (pos : 0<N x) (sm : ContDiffAt ℝ 2 N x) (fEq : angularNormOperator N =ᶠ[𝓝 x] fun _=>A) (vol : ∀ᶠ t in 𝓝 x,HasDerivAt y (κ/(Real.sqrt (N t))^3) t) : ∃ M : ℝ→ℝ,AnalyticAt ℝ M (y x) ∧ (fun t=>M (y t)) =ᶠ[𝓝 x] fun t=>(N t)⁻¹`
- [`Ericksen.Plane.Dilation.fully_twisting_excludes_sphere_trace`](../../lean/Ericksen/RegularSpherePhysicalTrace.lean#L43) · RegularSpherePhysicalTrace.lean, line 43 · §I.5.2 (p. 166)
  `theorem fully_twisting_excludes_sphere_trace {d : V} (iso : IsolatedBrackets d) (pos : ∀ i,0<d i) (inj : Function.Injective d) (D Y : Generator 1) (center : Y.field 0=0) (f : BasedFrame d) (hx : dot f.point f.point=1) (twist : ∀ i,principalTwist f.axes i f.point≠0) : ¬ ∃ G : V → Mat,physicalSphereTraceAt f D Y G ∧ ∀ x,dot x x=1 → ∃ g : BasedFrame d,g.point=x ∧ physicalSphereTraceAt g D Y G`

## A33 · A pole viewed at its own distance

I.4–6, pp. 162–171 · A second blow-up

**Same argument.** Both use nonremovability to keep the rescaled brackets away from zero, then pass to a real spiral tangent.

**Formal scope.** Lean obtains convergence on compact sets. Uniform control in longitude requires separate moving-center estimates.

- [`Ericksen.Plane.Dilation.pole_distance_spiral_tangent`](../../lean/Ericksen/PoleDistanceSpiralTangent.lean#L18) · PoleDistanceSpiralTangent.lean, line 18 · §I.5.5 (p. 168)
  `theorem pole_distance_spiral_tangent {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) (g : ℕ→BasedFrame d) (δ : ℕ→ℝ) (pd : ∀ n,0<δ n) (small : Tendsto δ atTop (𝓝 0)) (m M : ℝ) (pm : 0<m) (bd : ∀ n,δ n*‖brackets (g n).state‖∈Icc m M) (Y D : Generator 1) (q : V) (cen : D.field q=0) (K : Set V) (ck : IsCompact K) (away : (0:V)∉K) (band : ∀ n,(g n).point-q∈K) (push : ∀ n,∀ᶠ y in 𝓝 (g n).chart.base.coords,fderiv ℝ (placed (g n).chart) y (Y.field y)=D.field (placed (g n).chart y)) {r : ℝ} (pr : 0<r) (T : V→RulerData) (jet : RulerJetLimit d r (fun n=>radiusRulers (g n) (δ n)) T) (L : V→(Fin 3→V)) (an : AnalyticOnNhd ℝ L univ) (o : V) (ag : L =ᶠ[𝓝 o] fun y=>Frame.stateStrain d (T (tubeLogPosition y-tubeLogPosition o))) : ∃ (u v : V) (a : TranslationChartAt d T (ball (0:V) r) u v 0) (C : AlignedCylinder a.frame.chart u v), u≠0 ∧ v≠0 ∧ Set.range (fun h=>C.h.act (cyl 0 0 h)+tubeLogPosition o)={y : V | y 0=0 ∧ y 1=0}`
- [`Ericksen.Plane.Dilation.pole_smooth_subsequence`](../../lean/Ericksen/PoleCompactDiagonal.lean#L38) · PoleCompactDiagonal.lean, line 38 · §I.5.5 (p. 168)
  `theorem pole_smooth_subsequence (T : ℕ→V→(Fin 3→V)) (L : V→(Fin 3→V)) (conv : ∀ w,TendstoLocallyUniformlyOn (fun n=>poleTensorWord w (T n)) (poleTensorWord w L) (bracketZoomFilter : Filter ℕ) univ) : ∃ φ : ℕ→ℕ,StrictMono φ ∧ ∀ K : Set V,IsCompact K → ∀ w, TendstoUniformlyOn (fun n=>poleTensorWord w (T (φ n))) (poleTensorWord w L) atTop K`
- [`Ericksen.Plane.Dilation.physical_pressure_pairwise_interpolation`](../../lean/Ericksen/PolarPressureInterpolation.lean#L27) · PolarPressureInterpolation.lean, line 27 · §I.6.1 (p. 170)
  `theorem physical_pressure_pairwise_interpolation {d : V} (pos : ∀ i, 0 < d i) (inj : Function.Injective d) (f : BasedFrame d) (pm pp : V → ℝ) (minus : pressureBalances (fun x => (pullMetric (placed f.chart) x).adjugate) pm f.chart.base.coords) (plus : pressureBalances (spatialB f.chart) pp f.point) (i : Fin 3) : let h`
- [`Ericksen.Plane.Dilation.physical_paired_pole_alternative`](../../lean/Ericksen/PhysicalPairedPoleAlternative.lean#L66) · PhysicalPairedPoleAlternative.lean, line 66 · §I.3.4 (p. 161); §I.4.1 (p. 162)
  `theorem physical_paired_pole_alternative {d} (pos : ∀ i,0<d i) (inj : Function.Injective d) (f : BasedFrame d) (Y D : Generator 1) (q p : V) (cy : Y.field q=0) (cp : D.field p=0) (off : Y.rotation (f.chart.base.coords-q)≠0) (law : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (Y.field y)=D.field (placed f.chart y)) : let c:=poleSeedBand f Y D q cy ∃ (U : Mat) (r ω : ℝ) (b : shellStrip),U.transpose*U=1 ∧ U.det=1 ∧ Y.spin=ω • U.mulVec (basisVector 2) ∧ 0<r ∧ 0<ω ∧ f.chart.base.coords=materialShellMark q U r b ∧ ∃ (S : C(shellStrip,AmbientGerm (id : V → V))) (G : shellStrip → V), S b=sheet (placed f.chart) (materialShellMark q U r b) ∧ (∀ z,(S z).base=materialShellMark q U r z ∧ materialRealizedGerm d c (S z)) ∧ (∀ z (F : V → V),S z∈graph F univ → G =ᶠ[𝓝 z] F ∘ materialShellMark q U r) ∧ ∃ C≥0,∃ k>0,∀ e : ℝ,e=0 ∨ e=Real.pi → ∃ T : V,dot T T=1 ∧ (∀ z : shellStrip,dist (corotatingDirection D p (G z)) T≤C*|z.val.1-e|) ∧ (polarCapExtends d c U r e S ∨ (D.rotation T=0 ∧ ∀ (z : shellStrip) (h : BasedFrame d), h.chart.base.coords=materialShellMark q U r z → S z∈graph (placed h.chart) univ → |z.val.1-e|≤k → k/|z.val.1-e|≤‖brackets h.state‖))`
- [`Ericksen.Plane.Dilation.pole_distance_bracket_floor`](../../lean/Ericksen/PoleDistanceBracketFloor.lean#L19) · PoleDistanceBracketFloor.lean, line 19 · §I.5.5 (p. 168)
  `theorem pole_distance_bracket_floor {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) : ∃ m>0,∀ (D Y : Generator 1) (U : Mat) (ort : U.transpose*U=1) (S : C(shellStrip,realizedSphereInverses d D Y)),(∀ z,inverseSphereProjection d D Y (S z)=angularSphereMap U ort z.val) → ∀ e : ℝ,(e=0 ∨ e=Real.pi) → ¬angularCapSection (inverseSphereProjection d D Y) U ort e S → ∀ z : shellStrip,|z.val.1-e|≤Real.pi/2 → ∀ f : BasedFrame d,realizesSphereInverse D Y (S z).val f → m<Real.sin z.val.1*‖brackets f.state‖ ∧ ∀ g : BasedFrame (fun i=>(d i)⁻¹),g.chart=reciprocalChart f.chart → m<Real.sin z.val.1*‖brackets g.state‖`
- [`Ericksen.Plane.Dilation.pole_dyadic_record_scales`](../../lean/Ericksen/PolarDyadicRecords.lean#L55) · PolarDyadicRecords.lean, line 55 · §I.5.6 (p. 168)
  `theorem pole_dyadic_record_scales (M : ℝ→ℝ) (mono : MonotoneOn M (Ioc 0 1)) (unb : ∀ C : ℝ,∃ u∈Ioc (0:ℝ) 1,C*u<M u) : ∃ j : ℕ→ℕ,StrictMono j ∧ Tendsto (fun n=>poleDyadic (j n)) atTop (𝓝 0) ∧ Tendsto (fun n=>M (poleDyadic (j n))/poleDyadic (j n)) atTop atTop ∧ ∀ n,0<poleDyadic (j n) ∧ 2*poleDyadic (j n)≤1 ∧ M (2*poleDyadic (j n))≤2*M (poleDyadic (j n))`
- [`Ericksen.Plane.Dilation.physical_pole_phase_exclusion`](../../lean/Ericksen/PolarFrozenPhase.lean#L79) · PolarFrozenPhase.lean, line 79 · §I.5.6 (p. 168)
  `theorem physical_pole_phase_exclusion (L : V→(Fin 3→V)) (metric : PhysicalPoleMetrics L) (b : ℝ) (v : P→P) (x : P) (inside : x∈poleLogDisk b) (unit : ‖v x‖=1) (sm : ∀ y∈poleLogDisk b,ContDiffAt ℝ 2 v y) (bound : ∀ t : ℝ,∃ C : ℝ,∀ l : ℝ,l<b → ‖v ![l,t]‖≤C*Real.exp l) : ¬∃ N : Matrix (Fin 2) (Fin 2) ℝ, (∀ y : V,poleHorizontalMetric polePhysicalPose (Inv.inv (α:=Mat) (L y)) y=Real.exp (2*y 0) • N) ∧ ∀ y∈poleLogDisk b,curl (phaseJac v y)=0 ∧ contraction (![1,0,1]:Sym) (phaseJac v y)=0 ∧ contraction (![N 1 1,-N 0 1,N 0 0]:Sym) (phaseJac v y)=0`
- [`Ericksen.Plane.Dilation.marked_paired_pole_pressure`](../../lean/Ericksen/MarkedPairedPolePressure.lean#L22) · MarkedPairedPolePressure.lean, line 22 · §I.5.3 (p. 167)
  `theorem marked_paired_pole_pressure {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d) : ∃ N : ℕ,1≤N ∧ ∀ (D Y : Generator 1) (q : V),D.field q=0 → ∀ (cy : Y.field 0=0) (f : BasedFrame d), dot f.point f.point=1 → Y.rotation f.point≠0 → (∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (D.field y)=Y.field (placed f.chart y)) → (∀ i,principalTwist f.axes i f.point≠0) → ∀ o : V, ∃ (U : Mat) (ω : ℝ) (b : shellStrip) (ort : U.transpose*U=1) (S : C(shellStrip,realizedSphereInverses d D Y)) (e : ℝ) (h : BasedFrame (fun j=>(d j)⁻¹)) (i : Fin 3),U.det=1 ∧ 0<ω ∧ Y.spin=ω • U.mulVec (basisVector 2) ∧ realizesSphereInverse D Y (S b).val f ∧ (∀ z,inverseSphereProjection d D Y (S z)=angularSphereMap U ort z.val) ∧ (e=0 ∨ e=Real.pi) ∧ ¬angularCapSection (inverseSphereProjection d D Y) U ort e S ∧ h.chart=reciprocalChart f.chart ∧ ∃ (g : DevelopedPolarFamily (fun j=>(d j)⁻¹) (poleSeedBand h Y D 0 cy) q U ω (ambientInverseStrip S)) (P : Fin 3→V→ℝ), (∀ j,P j o=0) ∧ (∀ j x,HasFDerivAt (P j) ((forceForm (materialProjectorStress (fun j=>(d j)⁻¹) (placed (g.frame x).chart) j) (tubeLogPosition x)).comp (fderiv ℝ tubeLogPosition x)) x) ∧ (∀ x,P 0 x+P 1 x+P 2 x=0) ∧ ∀ l h : ℝ,0<l → l≤h → ∀ w : PolarTubeTest l h, ∃ C>0,∃ ε>0,∀ a T : ℝ,0<T → (∀ b : ℝ,0<b → b<ε → |polarBoxIntegral l h (fun x=>polarTestWeights w x 0*(P i (polarPrismLabel b (Real.cos e) (a+T,x))- P i (polarPrismLabel b (Real.cos e) (a,x))))/T|≤C*((1+T⁻¹)*b^(2*(N:ℝ)⁻¹)+b^(1+(N:ℝ)⁻¹))) ∧ ∀ A : Set V,IsOpen A → IsPreconnected A → (∀ x∈A,fderiv ℝ (P i) (x+polarAngularStep T)=fderiv ℝ (P i) x) → (∀ᶠ b : ℝ in 𝓝[>] 0,∀ x∈Icc 1 2 ×ˢ Icc l h,polarPrismLabel b (Real.cos e) (a,x)∈A) → ∀ x∈A,P i (x+polarAngularStep T)=P i x`

## A34 · The last twist along a principal line

I.7, pp. 171–174 · Quantitative rigidity

**Translation.** The paper integrates a logarithmic derivative. Lean can estimate radius squared times twist directly through zeros.

**Formal scope.** The same vanishing follows on complete inward curves and returns to the original mark.

- [`Ericksen.Plane.Dilation.pole_bounded_line_twist_zero`](../../lean/Ericksen/PolarPrincipalLineGrowth.lean#L51) · PolarPrincipalLineGrowth.lean, line 51 · §I.7.4 (p. 173)
  `theorem pole_bounded_line_twist_zero {h v : ℝ → ℝ} {U C M : ℝ} (pU : 0<U) (pC : 0≤C) (reg : ∀ t,t∈Ioc 0 U → HasDerivAt h (v t) t) (law : ∀ t,t∈Ioc 0 U → |v t+(2/t)*h t|≤C*|h t|) (bounded : ∀ t,t∈Ioc 0 U → |h t|≤M) : h U=0`
- [`Ericksen.Plane.Dilation.marked_open_tube_vanishing`](../../lean/Ericksen/MarkedOpenTubeVanishing.lean#L9) · MarkedOpenTubeVanishing.lean, line 9 · §I.7.4 (p. 173)
  `theorem marked_open_tube_vanishing {d : V} (pos : ∀ j,0<d j) (inj : Function.Injective d) (D Y : Generator 1) (q : V) (cd : D.field q=0) (cy : Y.field 0=0) (f : BasedFrame d) (unit : dot f.point f.point=1) (off : Y.rotation f.point≠0) (law : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (D.field y)=Y.field (placed f.chart y)) (twist : ∀ i,principalTwist f.axes i f.point≠0) : ∃ (U : Mat) (spinRate : ℝ) (b : shellStrip) (ort : U.transpose*U=1) (S : C(shellStrip,realizedSphereInverses d D Y)) (e : ℝ) (p : BasedFrame (fun i=>(d i)⁻¹)),U.det=1 ∧ 0<spinRate ∧ Y.spin=spinRate • U.mulVec (basisVector 2) ∧ realizesSphereInverse D Y (S b).val f ∧ (∀ z,inverseSphereProjection d D Y (S z)=angularSphereMap U ort z.val) ∧ (e=0 ∨ e=Real.pi) ∧ ¬angularCapSection (inverseSphereProjection d D Y) U ort e S ∧ p.chart=reciprocalChart f.chart ∧ ∃ g : DevelopedPolarFamily (fun i=>(d i)⁻¹) (poleSeedBand p Y D 0 cy) q U spinRate (ambientInverseStrip S), PoleMatchedDevelopment g ∧ PoleVerifiedPhaseBounds g e ∧ ∃ i s δ B,PoleIsolatedLabel g e i s δ B ∧ PoleQuantitativeAngles g e i ∧ ∃ j,j≠i ∧ PoleRadialLine g e j ∧ PoleCompletePrincipalLines g e j ∧ PoleOpenTubeVanishing g e j`
- [`Ericksen.Plane.Dilation.normalized_rotating_mark_exclusion`](../../lean/Ericksen/PolarMarkedTwistReturn.lean#L63) · PolarMarkedTwistReturn.lean, line 63 · §I.7.4 (p. 173)
  `theorem normalized_rotating_mark_exclusion {d : V} (pos : ∀ j,0<d j) (inj : Function.Injective d) (D Y : Generator 1) (q : V) (cd : D.field q=0) (cy : Y.field 0=0) (f : BasedFrame d) (unit : dot f.point f.point=1) (off : Y.rotation f.point≠0) (law : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (D.field y)=Y.field (placed f.chart y)) : ∃ j,principalTwist f.axes j f.point=0`
- [`Ericksen.Plane.Dilation.pole_real_log_limit_rigidity`](../../lean/Ericksen/PolarLogRealRigidity.lean#L79) · PolarLogRealRigidity.lean, line 79 · §I.7.3 (p. 172)
  `theorem pole_real_log_limit_rigidity {f : P → ℝ} {a M : ℝ} (reg : ∀ p : P,p 0<a → ContDiffAt ℝ 2 f p) (law : ∀ p : P,p 0<a → poleLogForcing (fun y => (f y:ℂ)) p=0) (bounded : ∀ p : P,p 0<a → ∀ j : Fin 2,|dir (basisVector j) f p|≤M) : ∀ p : P,p 0<a → ∀ j : Fin 2,dir (basisVector j) f p=0`
- [`Ericksen.Plane.Dilation.pole_physical_quantitative_angles`](../../lean/Ericksen/PolarPhysicalAngleRate.lean#L61) · PolarPhysicalAngleRate.lean, line 61 · §I.7.3 (p. 172)
  `theorem pole_physical_quantitative_angles {d c q U w S e s δ B i} (g : DevelopedPolarFamily d c q U w S) (pos : ∀ j,0<d j) (inj : Function.Injective d) (H : PoleMatchedDevelopment g) (pole : e=0 ∨ e=Real.pi) (E : PoleVerifiedPhaseBounds g e) (iso : PoleIsolatedLabel g e i s δ B) : PoleQuantitativeAngles g e i`
- [`Ericksen.Plane.Dilation.marked_quantitative_radial_line`](../../lean/Ericksen/MarkedQuantitativeRadialLine.lean#L9) · MarkedQuantitativeRadialLine.lean, line 9 · §I.7.4 (p. 173)
  `theorem marked_quantitative_radial_line {d : V} (pos : ∀ j,0<d j) (inj : Function.Injective d) (D Y : Generator 1) (q : V) (cd : D.field q=0) (cy : Y.field 0=0) (f : BasedFrame d) (unit : dot f.point f.point=1) (off : Y.rotation f.point≠0) (law : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (D.field y)=Y.field (placed f.chart y)) (twist : ∀ i,principalTwist f.axes i f.point≠0) : ∃ (U : Mat) (spinRate : ℝ) (b : shellStrip) (ort : U.transpose*U=1) (S : C(shellStrip,realizedSphereInverses d D Y)) (e : ℝ) (p : BasedFrame (fun i=>(d i)⁻¹)),U.det=1 ∧ 0<spinRate ∧ Y.spin=spinRate • U.mulVec (basisVector 2) ∧ realizesSphereInverse D Y (S b).val f ∧ (∀ z,inverseSphereProjection d D Y (S z)=angularSphereMap U ort z.val) ∧ (e=0 ∨ e=Real.pi) ∧ ¬angularCapSection (inverseSphereProjection d D Y) U ort e S ∧ p.chart=reciprocalChart f.chart ∧ ∃ g : DevelopedPolarFamily (fun i=>(d i)⁻¹) (poleSeedBand p Y D 0 cy) q U spinRate (ambientInverseStrip S), PoleMatchedDevelopment g ∧ PoleVerifiedPhaseBounds g e ∧ ∃ i s δ B,PoleIsolatedLabel g e i s δ B ∧ PoleQuantitativeAngles g e i ∧ ∃ j,j≠i ∧ PoleRadialLine g e j`
- [`Ericksen.Plane.Dilation.marked_polar_angle_gradient`](../../lean/Ericksen/MarkedPolarAngleGradient.lean#L9) · MarkedPolarAngleGradient.lean, line 9 · §I.7.2 (p. 171); §I.7.3 (p. 172)
  `theorem marked_polar_angle_gradient {d : V} (pos : ∀ j,0<d j) (inj : Function.Injective d) (D Y : Generator 1) (q : V) (cd : D.field q=0) (cy : Y.field 0=0) (f : BasedFrame d) (unit : dot f.point f.point=1) (off : Y.rotation f.point≠0) (law : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (D.field y)=Y.field (placed f.chart y)) (twist : ∀ i,principalTwist f.axes i f.point≠0) : ∃ (U : Mat) (spinRate : ℝ) (b : shellStrip) (ort : U.transpose*U=1) (S : C(shellStrip,realizedSphereInverses d D Y)) (e : ℝ) (p : BasedFrame (fun i=>(d i)⁻¹)),U.det=1 ∧ 0<spinRate ∧ Y.spin=spinRate • U.mulVec (basisVector 2) ∧ realizesSphereInverse D Y (S b).val f ∧ (∀ z,inverseSphereProjection d D Y (S z)=angularSphereMap U ort z.val) ∧ (e=0 ∨ e=Real.pi) ∧ ¬angularCapSection (inverseSphereProjection d D Y) U ort e S ∧ p.chart=reciprocalChart f.chart ∧ ∃ g : DevelopedPolarFamily (fun i=>(d i)⁻¹) (poleSeedBand p Y D 0 cy) q U spinRate (ambientInverseStrip S), PoleMatchedDevelopment g ∧ PoleVerifiedPhaseBounds g e ∧ ∃ i s δ B,PoleIsolatedLabel g e i s δ B ∧ PoleLogAngleEstimate g (Real.cos e) i ∧ PoleSlabGradientDecay g e i`
- [`Ericksen.Plane.Dilation.pole_physical_complete_lines`](../../lean/Ericksen/PolarCompletePrincipalLine.lean#L61) · PolarCompletePrincipalLine.lean, line 61 · §I.7.4 (p. 173)
  `theorem pole_physical_complete_lines {d c q U w S e i s δ B} (g : DevelopedPolarFamily d c q U w S) (pos : ∀ j,0<d j) (inj : Function.Injective d) (H : PoleMatchedDevelopment g) (pole : e=0 ∨ e=Real.pi) (E : PoleVerifiedPhaseBounds g e) (iso : PoleIsolatedLabel g e i s δ B) : ∃ j,j≠i ∧ PoleRadialLine g e j ∧ PoleCompletePrincipalLines g e j`

## A35 · Putting pressure back into the theorem

Secs. 10, 19, pp. 34, 59–61 · Converse

**Scope.** Both recover local pressure from each listed row. Boundary loading is an interpretation of the resulting stress.

**Formal scope.** The formal converse needs no interior theorem or dimension bound. It asserts no prescribed global traction.

- [`Ericksen.Variable.finite_universal_of_listed_germ`](../../lean/Ericksen/FiniteListedSufficiency.lean#L17) · FiniteListedSufficiency.lean, line 17 · Theorem 10.1 (p. 34)
  `theorem finite_universal_of_listed_germ {e : PartialHomeomorph V V} {x : V} (listed : finiteListedGerm e x) : finiteUniversal e x`
- [`Ericksen.Local.incompressible_of_listed_F5`](../../lean/Ericksen/TwistEquilibrium.lean#L86) · TwistEquilibrium.lean, line 86 · Theorem 10.1 (p. 34)
  `theorem incompressible_of_listed_F5 (c : Chart) (A M K E R₀ : ℝ) (hA : 0<A) (h₀ : 0<R₀) (vol : A^2*M*E=1) (w : listedFamily c (.logCylinder A M K E R₀ hA h₀ vol)) : incompressible c`
- [`Ericksen.Local.sufficiency_proved`](../../lean/Ericksen/Sufficiency.lean#L30) · Sufficiency.lean, line 30 · Theorem 10.1 (p. 34)
  `theorem sufficiency_proved : sufficiency`
- [`Ericksen.Local.gradient_of_developments`](../../lean/Ericksen/ParametricEquilibrium.lean#L11) · ParametricEquilibrium.lean, line 11 · §19 (p. 59)
  `theorem gradient_of_developments (c : Chart) (g h : Motion) (X Y : V → V) (q : V) (J : Mat) (hx : g.act (X q) ∈ c.source) (dx : DifferentiableAt ℝ X q) (dy : DifferentiableAt ℝ Y q) (unit : IsUnit (jac X q)) (chain : J * jac X q = jac Y q) (agree : (fun t => (c.place ⟨g.act (X t)⟩).coords) =ᶠ[𝓝 q] h.act ∘ Y) : gradient c.place (g.act (X q)) = h.Q * J * g.Q.transpose`
- [`Ericksen.Local.incompressible_of_listed_regular`](../../lean/Ericksen/ParametricEquilibrium.lean#L32) · ParametricEquilibrium.lean, line 32 · §19 (p. 59)
  `theorem incompressible_of_listed_regular (f : Family) (src : ∀ q, f.regular q → map f.source (𝓝 q) = 𝓝 (f.source q)) (regular : ∀ (c : Chart) (g h : Motion) (q : V), c.base.coords = g.act (f.source q) → f.regular q → (fun t => (c.place ⟨g.act (f.source t)⟩).coords) =ᶠ[𝓝 q] h.act ∘ f.current → incompressible c) (c : Chart) (w : listedFamily c f) : incompressible c`
- [`Ericksen.Local.incompressible_of_listed_F4`](../../lean/Ericksen/SphereEquilibrium.lean#L164) · SphereEquilibrium.lean, line 164 · Theorem 10.1 (p. 34)
  `theorem incompressible_of_listed_F4 (c : Chart) (Q : Mat) (C : ℝ) (orth : Q.transpose*Q=1) (w : listedFamily c (.sphereSphere Q C orth)) : incompressible c`

## A36 · What the combined proof establishes

App. K, pp. 203–205 · Synthesis

**Scope.** The main project takes a dimension bound as input. The joint project supplies it from Appendix J.

**Formal scope.** Only the general finite-regularity necessity route here retains the external analytic principle. The converse is independent.

- [`Ericksen.AppendixJ.Integration.finite_classification`](../../lean-appendix-j/integration/PaperClassification.lean#L74) · PaperClassification.lean, line 74 · Theorem 10.1 (p. 34); Theorem 16.1 (p. 50); Theorem J.S1 (p. 175)
  `theorem finite_classification : finiteUniversal e x ↔ finiteListedGerm e x`
- [`Ericksen.AppendixJ.Integration.ordered_spectral_dimension`](../../lean-appendix-j/integration/PaperClassification.lean#L13) · PaperClassification.lean, line 13 · Theorem 16.1 (p. 50); Theorem J.S1 (p. 175)
  `theorem ordered_spectral_dimension : Variable.orderedSpectralDimensionBound`
- [`Ericksen.AppendixJ.Integration.classification_on_branches`](../../lean-appendix-j/integration/PaperClassification.lean#L18) · PaperClassification.lean, line 18 · Theorem 10.1 (p. 34); §11 (p. 37); §12 (p. 41)
  `theorem classification_on_branches (c : Chart) (an : tracePairVariesAt c → AnalyticAt ℝ (placed c) c.base.coords) : incompressible c ↔ listed c`
- [`Ericksen.Variable.listed_of_marked_branch_inputs`](../../lean/Ericksen/IncompressibleClassificationAssembly.lean#L35) · IncompressibleClassificationAssembly.lean, line 35 · Theorem 10.1 (p. 34)
  `theorem listed_of_marked_branch_inputs {c : Chart} (inc : incompressible c) (an : tracePairVariesAt c → AnalyticAt ℝ (placed c) c.base.coords) (bound : markedFixedDimension c) : listed c`
- [`Ericksen.Variable.finite_incompressible_classification`](../../lean/Ericksen/FiniteClassificationAssembly.lean#L27) · FiniteClassificationAssembly.lean, line 27 · Theorem 10.1 (p. 34)
  `theorem finite_incompressible_classification (morrey : analyticConstraintInterior) (bound : orderedSpectralDimensionBound) {e : PartialHomeomorph V V} {x : V} (hx : x∈e.source) (sf : ContDiffAt ℝ 3 (e : V→V) x) : finiteUniversal e x ↔ finiteListedGerm e x`
- [`Ericksen.AppendixJ.Integration.analytic_germ_classification`](../../lean-appendix-j/integration/PaperClassification.lean#L55) · PaperClassification.lean, line 55 · Theorem 10.1 (p. 34); §11 (p. 37); §12 (p. 41)
  `theorem analytic_germ_classification {e : PartialHomeomorph V V} {x : V} (hx : x ∈ e.source) (an : AnalyticAt ℝ (e : V → V) x) : finiteUniversal e x ↔ finiteListedGerm e x`
- [`Ericksen.AppendixJ.Integration.nine_classification`](../../lean-appendix-j/integration/PaperClassification.lean#L84) · PaperClassification.lean, line 84 · Lemma 9.3 (p. 31); Theorem 10.1 (p. 34)
  `theorem nine_classification : ((∀ᶠ z in 𝓝 x, (chartJac e z).det = 1) ∧ ∀ k : Fin 9, ∃ p, pressureBalances (strainElastic (finiteSpatialStrain e) (invariantMonomial (nineTrialDegrees k).1 (nineTrialDegrees k).2)) p (e x)) ↔ finiteListedGerm e x`

## J01 · Which dimension is needed?

J.S1, pp. 175, 202 · Statement and scope

**Scope.** The paper uses the reduced cone. Lean bounds the original quotient ring. Passing to the reduction gives the same bound.

**Formal scope.** The joint proof supplies the ordered input and also covers arbitrary labels at positive simple spectrum.

- [`Ericksen.AppendixJ.Integration.paper_dimension`](../../lean-appendix-j/integration/PaperDimension.lean#L16) · PaperDimension.lean, line 16 · Theorem 16.1 (p. 50); Theorem J.S1 (p. 175)
  `theorem paper_dimension : Algebra.trdeg ℂ (MvPolynomial (Fin 17) ℂ ⧸ paperIdeal d) ≤ 3`
- [`Ericksen.AppendixJ.Unordered.dimension_any_labels`](../../lean-appendix-j/AppendixJ/AnyLabels.lean#L67) · AnyLabels.lean, line 67 · Theorem J.S1 (p. 175); Theorem J.S2 (p. 189); §J.1.9 (p. 181); §J.3.6 (p. 192)
  `theorem dimension_any_labels : Algebra.trdeg ℂ (P ⧸ W) ≤ 3`
- [`Ericksen.AppendixJ.Integration.ordered_spectral_dimension`](../../lean-appendix-j/integration/PaperClassification.lean#L13) · PaperClassification.lean, line 13 · Theorem 16.1 (p. 50); Theorem J.S1 (p. 175)
  `theorem ordered_spectral_dimension : Variable.orderedSpectralDimensionBound`
- [`Ericksen.AppendixJ.Integration.paper_krull_dimension`](../../lean-appendix-j/integration/PaperDimension.lean#L39) · PaperDimension.lean, line 39 · Theorem 16.1 (p. 50); Theorem J.S1 (p. 175)
  `theorem paper_krull_dimension {I : Ideal StateRing} (inc : paperIdeal d ≤ I) : ringKrullDim (StateRing ⧸ I) ≤ 3`

## J02 · How to choose a smallest family

J.1.2–3, pp. 176–177 · Geometric construction

**Translation.** Choosing a smallest invariant family reverses inclusion when expressed through its vanishing ideal.

**Formal scope.** Lean selects the family off the vertex and proves the rank properties there. The ambient component may be singular.

- [`Ericksen.AppendixJ.PreservesEquations.select`](../../lean-appendix-j/AppendixJ/MinimalPuncture.lean#L49) · MinimalPuncture.lean, line 49 · §J.1.3 (p. 177)
  `theorem PreservesEquations.select (stable : PreservesEquations D I) (hit : HasPuncture I) : ∃ Z : Ideal P, I ≤ Z ∧ MinimalPuncture D Z`
- [`Ericksen.AppendixJ.MinimalPuncture.rank_constant`](../../lean-appendix-j/AppendixJ/PunctureRanks.lean#L53) · PunctureRanks.lean, line 53 · §J.1.3 (p. 177)
  `theorem MinimalPuncture.rank_constant (M : MinimalPuncture D Z) (A : Matrix m n P) (inv : ∀ k, PreservesEquations M.stable.induced (minorIdeal (A.map (Ideal.Quotient.mkₐ ℂ Z)) k)) {x y : Fin 17 → ℂ} (hx : x ∈ zeroLocus Z) (nx : x ≠ 0) (hy : y ∈ zeroLocus Z) (ny : y ≠ 0) : (A.map (eval x)).rank = (A.map (eval y)).rank`
- [`Ericksen.AppendixJ.MinimalPuncture.jacobian_rank`](../../lean-appendix-j/AppendixJ/PunctureJacobian.lean#L29) · PunctureJacobian.lean, line 29 · §J.1.3 (p. 177)
  `theorem MinimalPuncture.jacobian_rank (M : MinimalPuncture (stateDeriv B) Z) {x y : Fin 17 → ℂ} (hx : x ∈ zeroLocus Z) (nx : x ≠ 0) (hy : y ∈ zeroLocus Z) (ny : y ≠ 0) : ((relationRows f).map (eval x)).rank = ((relationRows f).map (eval y)).rank`
- [`Ericksen.AppendixJ.MinimalPuncture.prime`](../../lean-appendix-j/AppendixJ/MinimalPuncture.lean#L65) · MinimalPuncture.lean, line 65 · §J.1.3 (p. 177)
  `theorem MinimalPuncture.prime (m : MinimalPuncture D Z) : Z.IsPrime`
- [`Ericksen.AppendixJ.PreservesEquations.jacobian_ideals`](../../lean-appendix-j/AppendixJ/PunctureJacobian.lean#L22) · PunctureJacobian.lean, line 22 · §J.1.3 (p. 177)
  `theorem PreservesEquations.jacobian_ideals (h : PreservesEquations (stateDeriv B) Z) (k : ℕ) : PreservesEquations h.induced (minorIdeal ((relationRows f).map (Ideal.Quotient.mkₐ ℂ Z)) k)`

## J03 · Where the scale lives

G.S1 and J.1.2, pp. 115–117, 176 · Construction of the charts

**Translation.** The paper's scale charts become normalized bracket readings and a finite extension of function fields.

**Formal scope.** Lean establishes the projection data used in both the trace and growth arguments.

- [`Ericksen.AppendixJ.finite_bracket_projection`](../../lean-appendix-j/AppendixJ/ProjectionBasis.lean#L76) · ProjectionBasis.lean, line 76 · §J.1.2 (p. 176); §J.1.3 (p. 177); §J.1.4 (p. 177)
  `theorem finite_bracket_projection [Z.IsPrime] {B : Matrix (Fin 17) (Fin 3) P} (A : ConeDifferential Z B) (gen : PolynomialFractions G.φ) (cover : CoversPuncture Z) : Nonempty (FiniteBracketMap G A.dim)`
- [`Ericksen.AppendixJ.trdeg_of_jacobian_block`](../../lean-appendix-j/AppendixJ/JacobianDimension.lean#L55) · JacobianDimension.lean, line 55 · §J.1.9 (p. 181)
  `theorem trdeg_of_jacobian_block {k L : Type} [Field k] [Field L] [Algebra k L] [EssFiniteType k L] {ι : Type} [Fintype ι] {r n : ℕ} (order : Fin r ⊕ Fin n ≃ ι) (x : ι → L) (generate : IntermediateField.adjoin k (Set.range x) = ⊤) (p : Fin r → MvPolynomial ι k) (relations : ∀ i, aeval x (p i) = 0) (pivot : (Matrix.of (fun i j => aeval x (pderiv (order (.inl j)) (p i)))).det ≠ 0) : trdeg k L ≤ n`
- [`Ericksen.AppendixJ.GenericSlice.global_units`](../../lean-appendix-j/AppendixJ/GlobalRegularity.lean#L62) · GlobalRegularity.lean, line 62 · §J.1.3 (p. 177); §J.1.4 (p. 177)
  `theorem GenericSlice.global_units : G.globalUnits`
- [`Ericksen.AppendixJ.bracket_projection_exists`](../../lean-appendix-j/AppendixJ/ProjectionBasis.lean#L83) · ProjectionBasis.lean, line 83 · §J.1.2 (p. 176); §J.1.3 (p. 177); §J.1.4 (p. 177)
  `theorem bracket_projection_exists [Z.IsPrime] {B : Matrix (Fin 17) (Fin 3) P} (A : ConeDifferential Z B) (gen : PolynomialFractions G.φ) (cover : CoversPuncture Z) : Nonempty (BracketProjection G A.dim)`

## J04 · What transversality would imply

J.1.4, p. 177 · Curvature and logarithmic rows

**Different proof.** The paper takes a curvature power. Lean makes a determinant vanish because its rows annihilate a common direction.

**Formal scope.** This proves the local vanishing needed in the algebraic argument. The global obstruction still requires the trace test.

- [`Ericksen.AppendixJ.scale_top_of_trace`](../../lean-appendix-j/AppendixJ/ScaleTrace.lean#L81) · ScaleTrace.lean, line 81 · §J.1.4 (p. 177)
  `theorem scale_top_of_trace (T : ScaleTrace S) : ScaleTop S`
- [`Ericksen.AppendixJ.SliceFrames.scale_top_all`](../../lean-appendix-j/AppendixJ/ScaleTraceAll.lean#L46) · ScaleTraceAll.lean, line 46 · §J.1.3 (p. 177); §J.1.2 (p. 176); §J.1.4 (p. 177)
  `theorem SliceFrames.scale_top_all : ScaleTop F.atlas`
- [`Ericksen.AppendixJ.scale_two_generators`](../../lean-appendix-j/AppendixJ/ScaleRank.lean#L51) · ScaleRank.lean, line 51 · §J.1.4 (p. 177); §J.1.10 (p. 182)
  `theorem scale_two_generators (top : ScaleTop S) (rk : ScaleRanks S A h) (positive : 0 < (spatialRows A h).rank) : (spatialRows A h).rank ≤ 2 ∧ ∃ p v : Fin 3 → K, A *ᵥ p = 0 ∧ h ⬝ᵥ p = 1 ∧ A *ᵥ v = 0 ∧ h ⬝ᵥ v = 0 ∧ v ≠ 0 ∧ ∀ a b : K, a • v + b • p = 0 → a = 0 ∧ b = 0`
- [`Ericksen.AppendixJ.trace_invariant`](../../lean-appendix-j/AppendixJ/ScaleTrace.lean#L59) · ScaleTrace.lean, line 59 · §J.1.4 (p. 177)
  `theorem trace_invariant (T : ScaleTrace S) (b : X → Fin m → K) (reg : ∀ x j, b x j ∈ S.O x) (s : Finset (Fin m)) : T.trace (fun x => (mixedCup (fun i => scaleForm S (if i ∈ s then b else 0)) x).det) = T.trace (fun x => (mixedCup (fun _ => S.g) x).det)`

## J05 · A top form on the overlaps

J.1.4, p. 177 · Classical reconstruction

**Companion interpretation.** Logarithmic transition forms explain why omitting an open set plays the role of a coboundary.

**Formal scope.** Lean works with explicit spans of forms. The cohomological interpretation here is supplied by the companion.

- [`Ericksen.AppendixJ.chartVolume_survives`](../../lean-appendix-j/AppendixJ/ProjectionTrace.lean#L59) · ProjectionTrace.lean, line 59 · §J.1.2 (p. 176); §J.1.4 (p. 177)
  `theorem chartVolume_survives (ht : AlgebraicIndependent ℂ t) (nz : C.logVolume ≠ 0) (reg : RegularPush (E := E) C t) : C.volume ∉ C.extensions`
- [`Ericksen.AppendixJ.ChartWeights.face_mem`](../../lean-appendix-j/AppendixJ/ChartFaces.lean#L45) · ChartFaces.lean, line 45 · §J.1.4 (p. 177)
  `theorem ChartWeights.face_mem (z : V) (k : I) (f : I → J) (b : I → X → W) (h : ∀ i, D.clears (b i)) : D.P.average z (rowVolume (faceRows S k f b)) ∈ C.extensions`
- [`Ericksen.AppendixJ.mixed_boundary_in_faces`](../../lean-appendix-j/AppendixJ/ScaleFaces.lean#L166) · ScaleFaces.lean, line 166 · §J.1.4 (p. 177)
  `theorem mixed_boundary_in_faces (b : I → X → W) (reg : ∀ i x j, b i x j ∈ S.O x) (k : I) (c : X → W) (rc : ∀ x j, c x j ∈ S.O x) : (fun x => (mixedCup (Function.update (fun i => scaleForm S (b i)) k (logCorrection S c)) x).det) ∈ faceSpace S`

## J06 · Why the anchor must occur in the sample

J.1.4, p. 177 · The comparison with coboundaries

**Different proof.** In place of a smooth partition of unity, Lean clears denominators and averages finitely many regular corrections.

**Formal scope.** The determinant survives these corrections. This proves the required separation without identifying two cochain complexes.

- [`Ericksen.AppendixJ.mixed_boundary_in_faces`](../../lean-appendix-j/AppendixJ/ScaleFaces.lean#L166) · ScaleFaces.lean, line 166 · §J.1.4 (p. 177)
  `theorem mixed_boundary_in_faces (b : I → X → W) (reg : ∀ i x j, b i x j ∈ S.O x) (k : I) (c : X → W) (rc : ∀ x j, c x j ∈ S.O x) : (fun x => (mixedCup (Function.update (fun i => scaleForm S (b i)) k (logCorrection S c)) x).det) ∈ faceSpace S`
- [`Ericksen.AppendixJ.scale_trace_of_finite_tests`](../../lean-appendix-j/AppendixJ/ScaleFaces.lean#L285) · ScaleFaces.lean, line 285 · §J.1.4 (p. 177)
  `theorem scale_trace_of_finite_tests (L : Submodule ℂ K) (w : K) (hw : w ∉ L) (test : ∀ t : Finset (V → K), (∀ u ∈ t, IsScaleFace S u) → ∃ p : (V → K) →ₗ[ℂ] K, p (fun x => (mixedCup (fun _ => S.g) x).det) - w ∈ L ∧ ∀ u ∈ t, p u ∈ L) : Nonempty (ScaleTrace S)`
- [`Ericksen.AppendixJ.ChartWeights.face_mem`](../../lean-appendix-j/AppendixJ/ChartFaces.lean#L45) · ChartFaces.lean, line 45 · §J.1.4 (p. 177)
  `theorem ChartWeights.face_mem (z : V) (k : I) (f : I → J) (b : I → X → W) (h : ∀ i, D.clears (b i)) : D.P.average z (rowVolume (faceRows S k f b)) ∈ C.extensions`
- [`Ericksen.AppendixJ.ChartWeights.anchor_mem`](../../lean-appendix-j/AppendixJ/ChartFaces.lean#L20) · ChartFaces.lean, line 20 · §J.1.4 (p. 177)
  `theorem ChartWeights.anchor_mem (a : I → F) (b : F) (ha : ∀ i, D.admissible (a i)) (hb : D.admissible b) (f : I → J) (k : I) (z : V) : D.P.average z (rowVolume (fun i x => a i (f i) (x (f i)) - b (f k) (x (f k)))) ∈ C.extensions`

## J07 · The Jacobian denominator at a branch

J.1.4, p. 177 · Infrastructure for the field trace

**Different proof.** The trace route needs a new step at ramification, where dividing by a Jacobian can introduce a pole.

**Formal scope.** Lean proves trace regularity for the relevant wedges. The curvature proof has no corresponding division.

- [`Ericksen.AppendixJ.wedge_regularity`](../../lean-appendix-j/AppendixJ/WedgeRegularity.lean#L20) · WedgeRegularity.lean, line 20 · §J.1.4 (p. 177)
  `theorem wedge_regularity (unit : ∀ n : ℕ, 0 < n → IsUnit (n : T)) (base : ∀ r : T, differentialRow Δ (algebraMap T K r) ∈ Submodule.span T (Set.range Y)) (vol : Y.det ≠ 0) {x : I → K} (hx : ∀ i, IsIntegral T (x i)) {b : K} (hb : IsIntegral T b) : ∃ y : T, algebraMap T E y = Algebra.trace E K (b * relativeWedge Δ Y x)`
- [`Ericksen.AppendixJ.branch_vanish`](../../lean-appendix-j/AppendixJ/BranchBound.lean#L33) · BranchBound.lean, line 33 · §J.1.4 (p. 177)
  `theorem branch_vanish {f : B} (hf : f ∈ P) (nf : f ≠ 0) (df : D f ∈ Submodule.span B (Set.range Y)) (x : I → B) (b : B) (vol : Y.det ≠ 0) : ∃ a c : B, a ∉ P ∧ c ∈ P ∧ algebraMap B K a * (algebraMap B K f * (algebraMap B K b * ((Matrix.of fun i => D (x i)).det / Y.det))) = algebraMap B K c`
- [`Ericksen.AppendixJ.all_wedges_dual`](../../lean-appendix-j/AppendixJ/WedgeDuality.lean#L66) · WedgeDuality.lean, line 66 · §J.1.2 (p. 176); §J.1.4 (p. 177)
  `theorem all_wedges_dual (p : J) : WedgeDuality π C Δ p`
- [`Ericksen.AppendixJ.one_branch_row`](../../lean-appendix-j/AppendixJ/OneBranchRow.lean#L54) · OneBranchRow.lean, line 54 · §J.1.4 (p. 177)
  `theorem one_branch_row (fg : N.FG) : ∃ c : B, c ∉ P ∧ ∀ x, ∃ r : B, c • D x - r • D t ∈ N`
- [`Ericksen.AppendixJ.trace_at_place`](../../lean-appendix-j/AppendixJ/TraceContraction.lean#L23) · TraceContraction.lean, line 23 · §J.1.4 (p. 177)
  `theorem trace_at_place (F : Type) [Field F] [Algebra E F] [IsAlgClosed F] [Algebra R F] [IsScalarTower R E F] [Ring.DimensionLEOne (integralClosure R K)] (H : Ideal (integralClosure R F)) [H.IsPrime] {f : R} (nf : f ≠ 0) (hf : algebraMap R (integralClosure R F) f ∈ H) (x : K) (h : ∀ P : Ideal (integralClosure R K), P.IsMaximal → algebraMap R (integralClosure R K) f ∈ P → VanishesAbove P x) : VanishesAbove H (algebraMap E F (Algebra.trace E K x))`

## J08 · A coefficient that cannot disappear

J.1.4 and J.1.10, pp. 177, 182 · Degree and nonvanishing

**Different proof.** The paper integrates a top power. Lean extracts a Laurent coefficient of a field trace.

**Formal scope.** Lean proves nonvanishing with the signed projection degree. The identification with integration is a mathematical comparison.

- [`Ericksen.AppendixJ.logVolume_survives`](../../lean-appendix-j/AppendixJ/ProjectionTrace.lean#L46) · ProjectionTrace.lean, line 46 · §J.1.2 (p. 176); §J.1.4 (p. 177)
  `theorem logVolume_survives (ht : AlgebraicIndependent ℂ t) (nz : C.logVolume ≠ 0) (reg : RegularPush (E := E) C t) : C.logVolume ∉ C.extensions`
- [`Ericksen.AppendixJ.SliceFrames.scale_trace_all`](../../lean-appendix-j/AppendixJ/ScaleTraceAll.lean#L39) · ScaleTraceAll.lean, line 39 · §J.1.3 (p. 177); §J.1.2 (p. 176); §J.1.4 (p. 177)
  `theorem SliceFrames.scale_trace_all : Nonempty (ScaleTrace F.atlas)`
- [`Ericksen.AppendixJ.scale_rank_bound`](../../lean-appendix-j/AppendixJ/ScaleRank.lean#L37) · ScaleRank.lean, line 37 · §J.1.4 (p. 177); §J.1.10 (p. 182)
  `theorem scale_rank_bound (top : ScaleTop S) (rk : ScaleRanks S A h) (hor : A *ᵥ p = 0) (ver : h ⬝ᵥ p = 1) : (spatialRows A h).rank ≤ 2`
- [`Ericksen.AppendixJ.push_extensions`](../../lean-appendix-j/AppendixJ/ProjectionTrace.lean#L40) · ProjectionTrace.lean, line 40 · §J.1.2 (p. 176); §J.1.4 (p. 177)
  `theorem push_extensions (ht : AlgebraicIndependent ℂ t) (reg : RegularPush (E := E) C t) : C.extensions ≤ (awayFromConstant t).comap (logarithmicPush E C)`

## J09 · A flag with three one-dimensional pieces

J.2.6, pp. 185–186 · The two exact sequences

**Scope.** Lean contains the symbolic Chern relation with hypotheses. The completed dimension proof uses another route.

**Formal scope.** Lean discharges the curve bound by counting polynomial readings, without constructing the paper's intersection theory.

- [`Ericksen.AppendixJ.moving_whitney_relation`](../../lean-appendix-j/AppendixJ/MovingDimension.lean#L35) · MovingDimension.lean, line 35 · §J.2.6 (p. 185)
  `theorem moving_whitney_relation {R : Type*} [CommRing R] {k l j p q : R} (first : p+j = 0) (second : q+p*j = 0) (add : p = k+l) (prod : q = k*l) : k = -l-j ∧ l^2+l*j+j^2 = 0`
- [`Ericksen.AppendixJ.moving_dimension_one`](../../lean-appendix-j/AppendixJ/MovingDimension.lean#L45) · MovingDimension.lean, line 45 · §J.2.6 (p. 185)
  `theorem moving_dimension_one {R : Type*} [CommRing R] {k l j p q : R} (first : p+j = 0) (second : q+p*j = 0) (add : p = k+l) (prod : q = k*l) {m : ℕ} (motion : 0 < m) (signs : 2 ≤ m → ∃ deg : R →+ ℤ, 0 < deg (l^2) ∧ 0 ≤ deg (l*j) ∧ 0 ≤ deg (j^2)) : m = 1`
- [`Ericksen.AppendixJ.SliceFrames.moving_curve`](../../lean-appendix-j/AppendixJ/FlagCurve.lean#L38) · FlagCurve.lean, line 38 · §J.2.6 (p. 185); §J.1.10 (p. 182); §J.1.11 (p. 182)
  `theorem SliceFrames.moving_curve (two : srank = 2) : A.dim = 1`
- [`Ericksen.AppendixJ.SliceFrames.flag_curve`](../../lean-appendix-j/AppendixJ/FlagCurve.lean#L17) · FlagCurve.lean, line 17 · §J.2.6 (p. 185); §J.1.10 (p. 182); §J.1.11 (p. 182)
  `theorem SliceFrames.flag_curve {h p v : Fin 3 → K} (C : ScaleFlag F.atlas F.T.A h) (hp : F.T.A *ᵥ p = 0) (ep : h ⬝ᵥ p = 1) (hv : F.T.A *ᵥ v = 0) (ev : h ⬝ᵥ v = 0) (nv : v ≠ 0) : A.dim = 1`
- [`Ericksen.AppendixJ.SliceFrames.higher_laws`](../../lean-appendix-j/AppendixJ/FlagCurve.lean#L50) · FlagCurve.lean, line 50 · §J.2.6 (p. 185); §J.1.10 (p. 182); §J.1.11 (p. 182)
  `theorem SliceFrames.higher_laws (large : 2 ≤ A.dim) : Nonempty (ScaleTrace F.atlas) ∧ ∃ (S : Type) (_ring : CommRing S), srank = 2 → IntersectionInput S F.atlas F.T.A vrow`

## J10 · The cofactor reads the quotient line

J.2.6, pp. 185–186 · A dictionary in the function field

**Translation.** The cofactor is the quotient coordinate of the flag. Restricting covectors recovers its three dual pieces.

**Formal scope.** Lean supplies the evaluation identities. The line-bundle notation explains the signs of the shifts.

- [`Ericksen.AppendixJ.flag_grid`](../../lean-appendix-j/AppendixJ/FlagGrid.lean#L28) · FlagGrid.lean, line 28 · §J.2.6 (p. 185); §J.1.10 (p. 182); §J.1.11 (p. 182)
  `theorem flag_grid (hv : v ⬝ᵥ a = 0) (hp : p ⬝ᵥ a = 0) (hq : q ⬝ᵥ a = 1) (N : ℕ) (vertical : ∀ n ≥ N, gradeImage G n ≤ (dilationTest v p).lifts (gradeImage G (n+1))) (kernel : ∀ n ≥ N, ∀ i, gradeImage G (n+1) ≤ (kernelTest v (a i)).lifts (gradeImage G n)) : GridBound (twistSize G (motionSpace a) N)`
- [`Ericksen.AppendixJ.SliceFrames.flag_cutoffs`](../../lean-appendix-j/AppendixJ/TwistAtFrame.lean#L44) · TwistAtFrame.lean, line 44 · §J.2.6 (p. 185); §J.1.10 (p. 182); §J.1.11 (p. 182)
  `theorem SliceFrames.flag_cutoffs (cover : CoversPuncture Z) : ∃ N, (∀ n ≥ N, gradeImage G n ≤ (dilationTest v p).lifts (gradeImage G (n+1))) ∧ ∀ n ≥ N, ∀ i, gradeImage G (n+1) ≤ (kernelTest v (motionCofactor p v i)).lifts (gradeImage G n)`
- [`Ericksen.AppendixJ.kernel_twist`](../../lean-appendix-j/AppendixJ/FlagGrid.lean#L10) · FlagGrid.lean, line 10 · §J.2.6 (p. 185); §J.1.10 (p. 182); §J.1.11 (p. 182)
  `theorem kernel_twist {n : ℕ} (j : ℕ) (lift : ∀ i, gradeImage G (n+1) ≤ (kernelTest v (a i)).lifts (gradeImage G n)) : twistSpace G (motionSpace a) (n+1) (j+1) ≤ (kernelTest v 1).lifts (twistSpace G (motionSpace a) n j)`
- [`Ericksen.AppendixJ.dilation_twist`](../../lean-appendix-j/AppendixJ/FlagGrid.lean#L19) · FlagGrid.lean, line 19 · §J.2.6 (p. 185); §J.1.10 (p. 182); §J.1.11 (p. 182)
  `theorem dilation_twist {n : ℕ} (j : ℕ) (lift : gradeImage G n ≤ (dilationTest v p).lifts (gradeImage G (n+1))) : twistSpace G (motionSpace a) n j ≤ (dilationTest v p).lifts (twistSpace G (motionSpace a) (n+1) j)`

## J11 · A cutoff that works for every motion degree

J.2.6, pp. 185–186 · From local lifts to an inequality

**Different proof.** Lean builds lifts with one denominator cutoff for every motion degree. This replaces a global intersection calculation.

**Formal scope.** Lean proves an inequality on generated subspaces. It need not prove surjectivity onto all sections.

- [`Ericksen.AppendixJ.SliceFrames.flag_cutoffs`](../../lean-appendix-j/AppendixJ/TwistAtFrame.lean#L44) · TwistAtFrame.lean, line 44 · §J.2.6 (p. 185); §J.1.10 (p. 182); §J.1.11 (p. 182)
  `theorem SliceFrames.flag_cutoffs (cover : CoversPuncture Z) : ∃ N, (∀ n ≥ N, gradeImage G n ≤ (dilationTest v p).lifts (gradeImage G (n+1))) ∧ ∀ n ≥ N, ∀ i, gradeImage G (n+1) ≤ (kernelTest v (motionCofactor p v i)).lifts (gradeImage G n)`
- [`Ericksen.AppendixJ.twist_cutoff`](../../lean-appendix-j/AppendixJ/TwistCutoff.lean#L63) · TwistCutoff.lean, line 63 · §J.2.6 (p. 185); §J.1.2 (p. 176)
  `theorem twist_cutoff (cover : CoversPuncture Z) (loc : LocalTwist G L r s) : ∃ N : ℕ, ∀ n ≥ N, gradeImage G (n+r) ≤ L.lifts (gradeImage G (n+s))`
- [`Ericksen.AppendixJ.flag_grid`](../../lean-appendix-j/AppendixJ/FlagGrid.lean#L28) · FlagGrid.lean, line 28 · §J.2.6 (p. 185); §J.1.10 (p. 182); §J.1.11 (p. 182)
  `theorem flag_grid (hv : v ⬝ᵥ a = 0) (hp : p ⬝ᵥ a = 0) (hq : q ⬝ᵥ a = 1) (N : ℕ) (vertical : ∀ n ≥ N, gradeImage G n ≤ (dilationTest v p).lifts (gradeImage G (n+1))) (kernel : ∀ n ≥ N, ∀ i, gradeImage G (n+1) ≤ (kernelTest v (a i)).lifts (gradeImage G n)) : GridBound (twistSize G (motionSpace a) N)`

## J12 · The quadratic class in the three shifts

J.2.6, pp. 185–186 · Classical reconstruction

**Companion interpretation.** Euler characteristics explain why the shifts recover the same quadratic class as the paper's Chern calculation.

**Formal scope.** The Riemann–Roch comparison is supplied here. The formal bound uses neither that theorem nor equality with the counted dimensions.

- [`Ericksen.AppendixJ.moving_whitney_relation`](../../lean-appendix-j/AppendixJ/MovingDimension.lean#L35) · MovingDimension.lean, line 35 · §J.2.6 (p. 185)
  `theorem moving_whitney_relation {R : Type*} [CommRing R] {k l j p q : R} (first : p+j = 0) (second : q+p*j = 0) (add : p = k+l) (prod : q = k*l) : k = -l-j ∧ l^2+l*j+j^2 = 0`
- [`Ericksen.AppendixJ.flag_grid`](../../lean-appendix-j/AppendixJ/FlagGrid.lean#L28) · FlagGrid.lean, line 28 · §J.2.6 (p. 185); §J.1.10 (p. 182); §J.1.11 (p. 182)
  `theorem flag_grid (hv : v ⬝ᵥ a = 0) (hp : p ⬝ᵥ a = 0) (hq : q ⬝ᵥ a = 1) (N : ℕ) (vertical : ∀ n ≥ N, gradeImage G n ≤ (dilationTest v p).lifts (gradeImage G (n+1))) (kernel : ∀ n ≥ N, ∀ i, gradeImage G (n+1) ≤ (kernelTest v (a i)).lifts (gradeImage G n)) : GridBound (twistSize G (motionSpace a) N)`
- [`Ericksen.AppendixJ.GridBound.no_quadratic`](../../lean-appendix-j/AppendixJ/GridGrowth.lean#L28) · GridGrowth.lean, line 28 · §J.2.6 (p. 185)
  `theorem GridBound.no_quadratic {H : ℕ → ℕ → ℤ} (b : GridBound H) (low : ∀ x y : ℕ, (x:ℤ)^2 ≤ H x y) : False`

## J13 · Why a quadratic lower bound is impossible

J.2.6, pp. 185–186 · The discrete proof

**Different proof.** A discrete maximum principle and a growth estimate replace positivity of an intersection number.

**Formal scope.** Lean excludes higher dimension with a finite barrier argument. The printed intersection proof remains separate.

- [`Ericksen.AppendixJ.GridBound.no_quadratic`](../../lean-appendix-j/AppendixJ/GridGrowth.lean#L28) · GridGrowth.lean, line 28 · §J.2.6 (p. 185)
  `theorem GridBound.no_quadratic {H : ℕ → ℕ → ℤ} (b : GridBound H) (low : ∀ x y : ℕ, (x:ℤ)^2 ≤ H x y) : False`
- [`Ericksen.AppendixJ.SliceFrames.moving_curve`](../../lean-appendix-j/AppendixJ/FlagCurve.lean#L38) · FlagCurve.lean, line 38 · §J.2.6 (p. 185); §J.1.10 (p. 182); §J.1.11 (p. 182)
  `theorem SliceFrames.moving_curve (two : srank = 2) : A.dim = 1`
- [`Ericksen.AppendixJ.grid_gain`](../../lean-appendix-j/AppendixJ/GridBarrier.lean#L36) · GridBarrier.lean, line 36 · §J.2.6 (p. 185)
  `theorem grid_gain {H : ℕ → ℕ → ℤ} (bound : GridBound H) {A B : ℤ} (d : ℕ) (hd : 1 ≤ d) (ha : 16*(d:ℤ)^2 ≤ A) (hb : 0 ≤ B) (low : ∀ x y : ℕ, A*(x:ℤ)^2+B*x*y ≤ H x y) (i j : ℕ) : (A-1)*(i:ℤ)^2+(B+d)*i*j ≤ H i j`
- [`Ericksen.AppendixJ.GridBound.iterate`](../../lean-appendix-j/AppendixJ/GridGrowth.lean#L14) · GridGrowth.lean, line 14 · §J.2.6 (p. 185)
  `theorem GridBound.iterate {H : ℕ → ℕ → ℤ} (b : GridBound H) (low : ∀ x y : ℕ, (x:ℤ)^2 ≤ H x y) (d : ℕ) (hd : 1 ≤ d) (k : ℕ) (hk : k ≤ d^2) (x y : ℕ) : (17*(d:ℤ)^2-k)*(x:ℤ)^2+(k:ℤ)*d*x*y ≤ 17*(d:ℤ)^2*H x y`
- [`Ericksen.AppendixJ.twist_square`](../../lean-appendix-j/AppendixJ/TwistGrowth.lean#L22) · TwistGrowth.lean, line 22 · §J.2.6 (p. 185); §J.1.2 (p. 176)
  `theorem twist_square (dim : 2 ≤ m) (fin : V.FG) {d : K} (hd : d ∈ V) (nd : d ≠ 0) (N n j : ℕ) : (n/2+1)^2 ≤ finrank ℂ (twistSpace G V (N+n) j)`

## J14 · A degree in the transport equation

J.2.7 and J.3.3, pp. 186–190 · Reordering the proof

**Translation.** The determinant of a local frame and its orders of vanishing encode the degree of the same kernel line.

**Formal scope.** Lean derives the rate as a ratio of degrees using local parameters and residues.

- [`Ericksen.AppendixJ.kernel_transport`](../../lean-appendix-j/AppendixJ/CurveFrame.lean#L75) · CurveFrame.lean, line 75 · §J.2.7 (p. 186); §J.3.2 (p. 189)
  `theorem kernel_transport (H : KernelBasis F v) : ∃ μ : Fin 3 → K, ∀ i, frameDerivative F i v = μ i • v`
- [`Ericksen.AppendixJ.curve_rate_value`](../../lean-appendix-j/AppendixJ/CurveDegree.lean#L41) · CurveDegree.lean, line 41 · §J.3.2 (p. 189); §J.3.3 (p. 190)
  `theorem curve_rate_value : C.rate = -(1 : ℂ) - (C.j : ℂ) / C.l ∧ -(1 : ℝ) - (C.j : ℝ) / C.l ≤ -1`
- [`Ericksen.AppendixJ.basic_part_residue`](../../lean-appendix-j/AppendixJ/CurveResidues.lean#L27) · CurveResidues.lean, line 27 · §J.2.7 (p. 186); §J.3.3 (p. 190)
  `theorem basic_part_residue (R : CurveResidues L F p v) (lift : VerticalTriple F p 1) (kill : VerticalTriple F v 0) {r : ℂ} (value : p ⬝ᵥ f = algebraMap ℂ K r) (ann : v ⬝ᵥ f = 0) (u : X → K) (nz : ∀ x, u x ≠ 0) (x : X) (localRow : ∀ i, L.scaleFrame x * (f i - logRow F (u x) i) ∈ D.regular x) (scale : ∀ i, L.scaleFrame x * (F.h i - logRow F (L.scaleFrame x) i) ∈ D.regular x) : R.res x (basicPart F f r) = (D.ord x (u x) : ℂ) - r * D.ord x (L.scaleFrame x)`
- [`Ericksen.AppendixJ.transport_rate_constant`](../../lean-appendix-j/AppendixJ/CurveForms.lean#L62) · CurveForms.lean, line 62 · §J.3.3 (p. 190)
  `theorem transport_rate_constant (jac : FrameJacobi F) (ker : KernelBasis F v) (lift : VerticalTriple F p 1) (trans : ∀ i, frameDerivative F i v = μ i • v) (i : Fin 3) : F.D i (p ⬝ᵥ μ) = 0`
- [`Ericksen.AppendixJ.curve_scale_degree`](../../lean-appendix-j/AppendixJ/ScaleSectionDegree.lean#L34) · ScaleSectionDegree.lean, line 34 · §J.1.4 (p. 177); §J.3.3 (p. 190)
  `theorem curve_scale_degree (R : ProjectiveResidues F i δ) (gen : PolynomialFractions G.φ) (one : A.dim = 1) (norm : δ (G.φ (X (F.T.s i))) = 1) (constant : ∀ a : K, (∀ y : ProjectiveReading Z, a ∈ G.ring y.q y.x) → ∃ c : ℂ, algebraMap ℂ K c = a) : let D := R.orders gen one ∃ T : Finset (ProjectiveReading Z), (∀ y ∉ T, D.ord y (F.atlas.σ y) = 0) ∧ 0 < ∑ y ∈ T, D.ord y (F.atlas.σ y)`
- [`Ericksen.AppendixJ.horizontal_residues`](../../lean-appendix-j/AppendixJ/FlagConstants.lean#L49) · FlagConstants.lean, line 49 · §J.3.3 (p. 190)
  `def horizontal_residues (loc : ScalePlaces D S) (dim : m = 1) (U : ScalarResidues D B.δ B.f) (x₀ : X) (hp : A *ᵥ p = 0) (ep : F.h ⬝ᵥ p = 1) (hv : A *ᵥ v = 0) (ev : F.h ⬝ᵥ v = 0) (nv : v ≠ 0) (L : CurveLines D) (ls : L.scaleFrame = S.σ) : CurveResidues L F p v where constants := spatial_constant B C U x₀ res x := (U.res x).comp (liftEvaluation B C x) logarithm x u nu := by change U.res x (differentialLift B C x ⬝ᵥ logRow F u) = _ rw [differential_lift_log,U.logarithm x u nu] regular x w _ _ reg := by rw [ls] at reg obtain ⟨a,ra,e⟩ := differential_lift_regular B C loc x reg change U.res x (differentialLift B C x ⬝ᵥ w) = _ rw [e,U.regular x a ra] total w wp wv T support := by have same (x : X) := horizontal_lift_change B C dim hp ep hv ev nv wp wv x x₀ change ∑ x ∈ T, U.res x (differentialLift B C x ⬝ᵥ w) = 0 refine (Finset.sum_congr rfl (fun x _ => congrArg (U.res x) (same x))).trans (U.total _ T ?_) intro x n rw [← same x] exact support x n`

## J15 · A residue as a trace defect

J.3.3, p. 190 · Proof of an invoked theorem

**Scope.** The paper invokes the residue theorem. Lean constructs the local residue by a finite-rank commutator.

**Formal scope.** Lean proves the local trace formula with the required sign. Global cancellation needs the next argument.

- [`Ericksen.AppendixJ.ResidueCoordinate.trace_residue`](../../lean-appendix-j/AppendixJ/TraceDifferential.lean#L40) · TraceDifferential.lean, line 40 · §J.3.2 (p. 189); §J.3.3 (p. 190)
  `theorem ResidueCoordinate.trace_residue (δ : Derivation ℂ K K) (norm : δ (U.t : K) ≠ 0) (chain : ∀ f, δ f = δ (U.t : K) * U.D f) (a f : K) : U.compression.symbol a f = U.residue δ (a * δ f)`
- [`Ericksen.AppendixJ.finiteTrace_cycle`](../../lean-appendix-j/AppendixJ/FiniteTrace.lean#L77) · FiniteTrace.lean, line 77 · §J.3.2 (p. 189); §J.3.3 (p. 190)
  `theorem finiteTrace_cycle (f : V →ₗ[ℂ] W) (g : W →ₗ[ℂ] V) (h : FiniteImage f) : finiteTrace V (g.comp f) = finiteTrace W (f.comp g)`
- [`Ericksen.AppendixJ.traceBracket_change`](../../lean-appendix-j/AppendixJ/TraceSymbol.lean#L32) · TraceSymbol.lean, line 32 · §J.3.2 (p. 189); §J.3.3 (p. 190)
  `theorem traceBracket_change {f f' : E} (h : FiniteImage (f-f')) (g : E) : traceBracket f g = traceBracket f' g`
- [`Ericksen.AppendixJ.chartResidue_simple`](../../lean-appendix-j/AppendixJ/ChartResidue.lean#L91) · ChartResidue.lean, line 91 · §J.3.2 (p. 189); §J.3.3 (p. 190)
  `theorem chartResidue_simple : logValue δ (chartResidue F gen one i δ y) (chartParameter F i y : K) = 1`
- [`Ericksen.AppendixJ.GenericSlice.local_noetherian`](../../lean-appendix-j/AppendixJ/CurveParameter.lean#L19) · CurveParameter.lean, line 19 · §J.3.2 (p. 189)
  `theorem GenericSlice.local_noetherian : IsNoetherianRing (G.ring q x)`

## J16 · Why the local defects cancel

J.3.3, p. 190 · A global finite-rank argument

**Scope.** Lean proves the global residue identity used in the paper by coordinating the local projections.

**Formal scope.** The application agrees. The finite-rank proof supplies a result that the paper takes as known.

- [`Ericksen.AppendixJ.uniform_pole_bound`](../../lean-appendix-j/AppendixJ/UniformPoleBound.lean#L30) · UniformPoleBound.lean, line 30 · §J.3.2 (p. 189); §J.3.3 (p. 190)
  `theorem uniform_pole_bound (inside : ∀ y ∈ S, h ∉ O y) (away : ∀ y ∉ S, h ∈ O y) (nz : h ≠ 0) (poles : ∀ a : K, {y | a ∉ O y}.Finite) (approx : ∀ v : ↥S → K, ∃ a : K, ∀ i : ↥S, v i - a ∈ O i.val) : ∃ n : ℕ, ∀ x : (i : ↥S) → (U i.val).space, ∃ b : K, (∀ y ∉ S, h^n * b ∈ O y) ∧ ∀ i : ↥S, h * ((x i : K) - b) ∈ O i.val`
- [`Ericksen.AppendixJ.traceBracket_cancel`](../../lean-appendix-j/AppendixJ/TraceCancellation.lean#L62) · TraceCancellation.lean, line 62 · §J.3.2 (p. 189); §J.3.3 (p. 190)
  `theorem traceBracket_cancel (j : V →ₗ[ℂ] W) (L : Submodule ℂ W) (fg : (L.comap j).FG) (cover : ∀ y, ∃ x, y - j x ∈ L) (f g : Module.End ℂ V) (a b : Module.End ℂ W) (ha : ∀ y ∈ L, a y ∈ L) (hb : ∀ y ∈ L, b y ∈ L) (comm : ∀ y, a (b y) = b (a y)) (ef : FiniteImage (a.comp j - j.comp f)) (eg : FiniteImage (b.comp j - j.comp g)) : traceBracket f g = 0`
- [`Ericksen.AppendixJ.chartResidue_sum`](../../lean-appendix-j/AppendixJ/ResidueTheorem.lean#L20) · ResidueTheorem.lean, line 20 · §J.3.2 (p. 189); §J.3.3 (p. 190)
  `theorem chartResidue_sum (a : K) : ∃ S : Finset (ProjectiveReading Z), (∀ y ∉ S, chartResidue F gen one i δ y a = 0) ∧ ∑ y ∈ S, chartResidue F gen one i δ y a = 0`
- [`Ericksen.AppendixJ.GenericSlice.approximate`](../../lean-appendix-j/AppendixJ/CurveApproximation.lean#L77) · CurveApproximation.lean, line 77 · §J.3.2 (p. 189); §J.3.3 (p. 190)
  `theorem GenericSlice.approximate (S : Finset (ProjectiveReading Z)) (v : ↥S → K) : ∃ a : K, ∀ i : ↥S, v i - a ∈ G.ring i.val.q i.val.x`
- [`Ericksen.AppendixJ.projectiveResidues`](../../lean-appendix-j/AppendixJ/ResidueTheorem.lean#L40) · ResidueTheorem.lean, line 40 · §J.3.2 (p. 189); §J.3.3 (p. 190)
  `noncomputable def projectiveResidues (norm : δ (G.φ (X (F.T.s i))) = 1) (dim : G.CurveCharts) (constant : ∀ a : K, (∀ y : ProjectiveReading Z, a ∈ G.ring y.q y.x) → ∃ c : ℂ, algebraMap ℂ K c = a) : ProjectiveResidues F i δ where res := chartResidue F gen one i δ regular y := chartResidue_regular F gen one i δ y norm simple y := chartResidue_simple F gen one i δ y norm finite a := by obtain ⟨S,h,_⟩ := chartResidue_sum F gen one i δ norm dim constant a exact ⟨S,h⟩ total a S h := by obtain ⟨T,k,s⟩ := chartResidue_sum F gen one i δ norm dim constant a exact (sum_support_independent _ S T h k).trans s`

## J17 · Where the pressure argument changes order

J.2.7–8, pp. 186–187 · One degree, two uses

**Different proof.** The paper propagates zeros of a section. Lean first computes a rate and cancels a nonzero scalar measuring the same degree.

**Formal scope.** Both force pressure to annihilate the kernel. The formal order of proof bypasses the zero-set argument.

- [`Ericksen.AppendixJ.pressure_kills_kernel`](../../lean-appendix-j/AppendixJ/CurvePressure.lean#L10) · CurvePressure.lean, line 10 · §J.2.7 (p. 186)
  `theorem pressure_kills_kernel (lift : VerticalTriple F p 1) (kill : VerticalTriple F v 0) (trans : ∀ i, frameDerivative F i v = μ i • v) (rate : CenterRate (p ⬝ᵥ μ)) (closed : ClosedRow F f) : v ⬝ᵥ f = 0`
- [`Ericksen.AppendixJ.pressure_kills_euler`](../../lean-appendix-j/AppendixJ/CurvePressure.lean#L21) · CurvePressure.lean, line 21 · §J.2.7 (p. 186)
  `theorem pressure_kills_euler (R : CurveResidues L F p v) (charts : MovingCharts L F v) (lift : VerticalTriple F p 1) (kill : VerticalTriple F v 0) (closed : ClosedRow F f) (ann : v ⬝ᵥ f = 0) (reg : ∀ x i, L.scaleFrame x * f i ∈ D.regular x) : p ⬝ᵥ f = 0`
- [`Ericksen.AppendixJ.curve_pressure_rank`](../../lean-appendix-j/AppendixJ/CurvePressure.lean#L63) · CurvePressure.lean, line 63 · §J.2.7 (p. 186)
  `theorem curve_pressure_rank {ι : Type*} [Fintype ι] (B : Matrix ι (Fin 3) K) (R : CurveResidues L F p v) (charts : MovingCharts L F v) (sp : RegularSpatial L F) (jac : FrameJacobi F) (lift : VerticalTriple F p 1) (kill : VerticalTriple F v 0) (closed : ∀ j, ClosedRow F (B j)) (reg : ∀ j x i, L.scaleFrame x * B j i ∈ D.regular x) : B.rank ≤ 1`
- [`Ericksen.AppendixJ.projected_pressure_bound`](../../lean-appendix-j/AppendixJ/FlagObstruction.lean#L42) · FlagObstruction.lean, line 42 · §J.2.7 (p. 186)
  `theorem projected_pressure_bound [CharZero K] (T : ScaleTrace S) (rk : ScaleRanks S A h) (two : (spatialRows A h).rank = 2) (cover : FlagCover S A h) (inter : IntersectionInput R S A h) (G : CurveRealization S A h) (triple : ∀ k, jacobiCycle G.F 0 1 2 k = 0) {ι : Type*} [Fintype ι] (B : Matrix ι (Fin 3) K) (cl : ∀ j, ClosedRow G.F (B j)) (reg : ∀ j x i, S.σ x * B j i ∈ G.D.regular x) : B.rank ≤ 1`
- [`Ericksen.AppendixJ.pressure_on_kernel`](../../lean-appendix-j/AppendixJ/CurveForms.lean#L68) · CurveForms.lean, line 68 · §J.2.7 (p. 186); §J.3.3 (p. 190)
  `theorem pressure_on_kernel (cl : ClosedRow F f) (kill : VerticalTriple F v 0) (trans : ∀ i, frameDerivative F i v = μ i • v) (i : Fin 3) : F.D i (v ⬝ᵥ f) + F.h i * (v ⬝ᵥ f) = μ i * (v ⬝ᵥ f)`

## J18 · A fixed point that cannot glue

J.3.4–5, pp. 190–191 · Affine geometry in a function field

**Translation.** The paper's putative global center becomes a rational vector satisfying local order inequalities in every chart.

**Formal scope.** Lean derives the same contradiction from degree. The inverse formula remains regular when a local angular matrix vanishes.

- [`Ericksen.AppendixJ.common_center`](../../lean-appendix-j/AppendixJ/MovingCenter.lean#L31) · MovingCenter.lean, line 31 · §J.3.5 (p. 191)
  `theorem common_center {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (H A : V →ₗ[K] V) (m : K) (p v y : V) (rotation : ∀ z, H (A z) - A (H z) = m • A z) (translation : H v - A p = m • v) (center : H y = p) (injective : Function.Injective (H - m • (LinearMap.id : V →ₗ[K] V))) : A y = v`
- [`Ericksen.AppendixJ.center_of_changed_lift`](../../lean-appendix-j/AppendixJ/MovingCenter.lean#L44) · MovingCenter.lean, line 44 · §J.3.5 (p. 191)
  `theorem center_of_changed_lift {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (H A : V →ₗ[K] V) (t : K) {y z p v : V} (proper : H y = p) (killing : A y = v) (lift : (H+t • A) z = p+t • v) (injective : Function.Injective (H+t • A)) : z = y`
- [`Ericksen.AppendixJ.fixed_kernel_impossible`](../../lean-appendix-j/AppendixJ/CurveTranslation.lean#L57) · CurveTranslation.lean, line 57 · §J.3.4 (p. 190)
  `theorem fixed_kernel_impossible (C : CurveDegreeData D) (prim : PrimitiveKernel D C.kernelFrame v) (nv : v ≠ 0) (sq : ∀ i, ∃ c : ℂ, v i^2 = algebraMap ℂ K c * v 0^2) : False`
- [`Ericksen.AppendixJ.moving_curve_excluded`](../../lean-appendix-j/AppendixJ/CurveExclusion.lean#L14) · CurveExclusion.lean, line 14 · Theorem J.S2 (p. 189); §J.3.3 (p. 190); §J.3.4 (p. 190); §J.3.5 (p. 191)
  `theorem moving_curve_excluded (R : CurveResidues L F p v) (charts : MovingCharts L F v) (sp : RegularSpatial L F) (lift : VerticalTriple F p 1) (kill : VerticalTriple F v 0) (triple : ∀ k, jacobiCycle F 0 1 2 k = 0) {s u : ℂ} (hs : s ≠ 0) (hu : u ≠ 0) (dif : u ≠ 1) (first : CurveSix F (curveKoszul F ![1,1,1])) (second : CurveSix F (curveKoszul F ![s,1,u])) : False`
- [`Ericksen.AppendixJ.no_contracted_curve`](../../lean-appendix-j/AppendixJ/CurveObstruction.lean#L25) · CurveObstruction.lean, line 25 · Theorem J.S2 (p. 189); §J.3.4 (p. 190); §J.3.5 (p. 191)
  `theorem no_contracted_curve (C : CurveDegreeData D) {s u : ℂ} (hs : s ≠ 0) (hu : u ≠ 0) (dif : u ≠ 1) (np : p ≠ 0) (nv : v ≠ 0) (prim : PrimitiveKernel D C.kernelFrame v) (lifts : LocalEulerLifts D C.scaleFrame p v) {Γ₁ Γ₂ : Fin 3 → Matrix (Fin 3) (Fin 3) K} (sk₁ : ∀ i, RulerSkew ![1,1,1] (Γ₁ i)) (sk₂ : ∀ i, RulerSkew ![algebraMap ℂ K s,1,algebraMap ℂ K u] (Γ₂ i)) (reg₁ : RegularConnection D C.scaleFrame Γ₁) (reg₂ : RegularConnection D C.scaleFrame Γ₂) (mot₁ : ContractedMotion Γ₁ (algebraMap ℂ K C.rate) p v) (mot₂ : ContractedMotion Γ₂ (algebraMap ℂ K C.rate) p v) : False`

## J19 · Four constant frames and two tangent tests

J.1.7–9, pp. 179–182 · A joint elimination

**Different proof.** The paper splits by commutator dimension. Lean eliminates the paired matrix equations together.

**Formal scope.** The four constant states agree. This classification alone gives no tangent bound on a varying component.

- [`Ericksen.AppendixJ.constant_unimodular`](../../lean-appendix-j/AppendixJ/ConstantTraces.lean#L123) · ConstantTraces.lean, line 123 · §J.1.7 (p. 179)
  `theorem constant_unimodular (w : SimpleRuler A B C) (h : CyclicClosure b) (g : FixedFlat b 1 1 1) (d : FixedFlat b A B C) : b.p = b.q ∧ b.r = b.t ∧ b.l = b.m`
- [`Ericksen.AppendixJ.four_constant_jets`](../../lean-appendix-j/AppendixJ/ConstantClassification.lean#L109) · ConstantClassification.lean, line 109 · §J.1.8 (p. 180)
  `theorem four_constant_jets {s u : ℝ} (s0 : 0 < s) (s1 : s < 1) (u1 : 1 < u) : Nat.card {x : Fin 17 → ℂ // ConstantJet s u x ∧ x 6 = 1} = 4`
- [`Ericksen.AppendixJ.Radix.actual_minors`](../../lean-appendix-j/AppendixJ/RadixMinors.lean#L59) · RadixMinors.lean, line 59 · §J.1.9 (p. 181)
  `theorem actual_minors : (s*u ≠ 1 → Jet.ordinary s u v w ≠ 0) ∧ (s*u = 1 → Jet.progression s u v w ≠ 0)`
- [`Ericksen.AppendixJ.constant_jet_normal_form`](../../lean-appendix-j/AppendixJ/ConstantClassification.lean#L45) · ConstantClassification.lean, line 45 · §J.1.7 (p. 179); §J.1.8 (p. 180)
  `theorem constant_jet_normal_form {s u : ℂ} (spec : SimpleRuler s 1 u) {x : Fin 17 → ℂ} (jet : ConstantJet s u x) (nz : x ≠ 0) : x 6 ≠ 0 ∧ ∃ v w : ℂ, jointNullCenter s u ![1,v,w] ∧ x = x 6 • heisenbergState v w`
- [`Ericksen.AppendixJ.Radix.ordinary_zero_iff`](../../lean-appendix-j/AppendixJ/RadixMinors.lean#L42) · RadixMinors.lean, line 42 · §J.1.9 (p. 181)
  `theorem ordinary_zero_iff : Jet.ordinary s u v w = 0 ↔ s*u = 1`
- [`Ericksen.AppendixJ.heisenberg_tangent_finrank`](../../lean-appendix-j/AppendixJ/HeisenbergTangent.lean#L26) · HeisenbergTangent.lean, line 26 · §J.1.9 (p. 181)
  `theorem heisenberg_tangent_finrank {m : ℕ} (A : Matrix (Fin m) (Fin 17) ℂ) (T : Submodule ℂ (Fin 17 → ℂ)) (tangent : T ≤ LinearMap.ker A.mulVecLin) (s u : ℝ) (row₁ row₂ : Fin 14 → Fin m) (col₁ col₂ : Fin 14 → Fin 17) (off : s*u ≠ 1 → (A.submatrix row₁ col₁).det ≠ 0) (onProgression : s*u = 1 → (A.submatrix row₂ col₂).det ≠ 0) : Module.finrank ℂ T ≤ 3`

## J20 · When the direction stays fixed

J.2.1–5, pp. 182–185 · Stationary rays

**Different proof.** Lean first sorts characters by independence. The paper sorts metric normal forms by commutator dimension.

**Formal scope.** Both reach the cylinder formula. The formal cases need not prove each printed subcase separately.

- [`Ericksen.AppendixJ.stationary_force_character`](../../lean-appendix-j/AppendixJ/StationaryFrame.lean#L65) · StationaryFrame.lean, line 65 · §J.2.2 (p. 183)
  `theorem stationary_force_character {s u : ℂ} {x : Fin 17 → ℂ} {F : Matrix (Fin 17) (Fin 3) ℂ} (rows : SpatialCoframe s u x F) (k : Fin 3 → ℂ) (col : ∀ j, F.col j = k j • jetEuler x) (a : Fin 2) (i j : Fin 3) : ∑ n, stationaryCoeff x k i j n * constantForce x a n = 0`
- [`Ericksen.AppendixJ.ray_system_shape`](../../lean-appendix-j/AppendixJ/RayClassification.lean#L38) · RayClassification.lean, line 38 · §J.2.5 (p. 185)
  `theorem ray_system_shape (spec : SimpleRuler A B C) (h : RaySystem t i j k A B C) : RayShape t i j k`
- [`Ericksen.AppendixJ.rank_one_cylinder`](../../lean-appendix-j/AppendixJ/RayCylinder.lean#L24) · RayCylinder.lean, line 24 · §J.2.1 (p. 182); §J.2.2 (p. 183); §J.2.5 (p. 185)
  `theorem rank_one_cylinder {Q : Type*} [CommRing Q] [Algebra ℂ Q] (π : MvPolynomial (Fin 17) ℂ →ₐ[ℂ] Q) (onto : Function.Surjective π) (χ : Q →ₐ[ℂ] ℂ) (D : Fin 3 → Derivation ℂ Q Q) (E : Derivation ℂ Q Q) {s u : ℂ} (spec : SimpleRuler s 1 u) (x : Fin 17 → ℂ) (nx : x ≠ 0) (euler : ∀ i, χ (E (π (X i))) = jetEuler x i) (hom : ∀ j, ⁅E,D j⁆ = D j) (br : ∀ i j f, χ (⁅D i,D j⁆ f) = ∑ n, constantCoeff x i j n * χ (D n f)) (rows : SpatialCoframe s u x ((fieldMatrix π D).map χ)) (rank : ((fieldMatrix π D).map χ).rank = 1) (lift : jetEuler x ∈ LinearMap.range ((fieldMatrix π D).map χ).mulVecLin) : ∃ m a b, (a ≠ 0 ∨ b ≠ 0) ∧ x = cylinderState m a b ∧ ∀ j, ((fieldMatrix π D).map χ).col j = cylinderRates m a b j • jetEuler x`
- [`Ericksen.AppendixJ.character_line`](../../lean-appendix-j/AppendixJ/RayLines.lean#L74) · RayLines.lean, line 74 · §J.2.4 (p. 184)
  `theorem character_line {u v w : ℂ} {t : ConstantBracket} (rate : RayCharacter t i j k i j k) (h : RayCharacter t i j k u v w) (ne : i*v ≠ j*u) : ∃ a b d e f, t = lineRay a b 1 d e f i j k`
- [`Ericksen.AppendixJ.plane_ray_shape`](../../lean-appendix-j/AppendixJ/RayPlane.lean#L32) · RayPlane.lean, line 32 · §J.2.3 (p. 183); §J.2.5 (p. 185)
  `theorem plane_ray_shape (spec : SimpleRuler A B C) (g : RayFlat (planeRay x y m l) 0 0 k 1 1 1) (d : RayFlat (planeRay x y m l) 0 0 k A B C) : RayShape (planeRay x y m l) 0 0 k`
- [`Ericksen.AppendixJ.cylinder_or_projected_line`](../../lean-appendix-j/AppendixJ/MovingDimension.lean#L10) · MovingDimension.lean, line 10 · §J.1.11 (p. 182); §J.2.1 (p. 182); §J.2.6 (p. 185)
  `theorem cylinder_or_projected_line {Q : Type*} [CommRing Q] [Algebra ℂ Q] (π : MvPolynomial (Fin 17) ℂ →ₐ[ℂ] Q) (onto : Function.Surjective π) (χ : Q →ₐ[ℂ] ℂ) (D : Fin 3 → Derivation ℂ Q Q) (E : Derivation ℂ Q Q) {s u : ℂ} (spec : SimpleRuler s 1 u) (x : Fin 17 → ℂ) (nx : x ≠ 0) (euler : ∀ i, χ (E (π (X i))) = jetEuler x i) (hom : ∀ j, ⁅E,D j⁆ = D j) (br : ∀ i j f, χ (⁅D i,D j⁆ f) = ∑ n, constantCoeff x i j n * χ (D n f)) (rows : SpatialCoframe s u x ((fieldMatrix π D).map χ)) (low : ((fieldMatrix π D).map χ).rank ≤ 2) (lift : jetEuler x ∈ range ((fieldMatrix π D).map χ).mulVecLin) : let F := (fieldMatrix π D).map χ (finrank ℂ (range (spatialProjection x F)) = 0 ∧ ∃ m a b, (a ≠ 0 ∨ b ≠ 0) ∧ x = cylinderState m a b ∧ ∀ j, F.col j = cylinderRates m a b j • jetEuler x) ∨ (F.rank = 2 ∧ finrank ℂ (range (spatialProjection x F)) = 1 ∧ finrank ℂ (ker (spatialProjection x F)) = 2 ∧ finrank ℂ (ker F.mulVecLin) = 1)`

## J21 · A different order of principal labels

J.5.4, p. 195 · Full generation and local charts

**Different proof.** At a failed pivot Lean exchanges the planar labels and reuses a section instead of computing a second one.

**Formal scope.** Lean proves that the full generated algebra survives relabeling. The alternative pivot calculation is unnecessary.

- [`Ericksen.AppendixJ.Third.swap_cover`](../../lean-appendix-j/AppendixJ/ThirdSwap.lean#L49) · ThirdSwap.lean, line 49 · §J.5.4 (p. 195); Local theorem J.S3 (p. 193)
  `theorem swap_cover {s u : ℝ} {b : ℂ} (hs : 0 < s) (hu : 0 < u) (s1 : s ≠ 1) (hb : b ≠ 0) : (alt s u).eval b ≠ 0 ∨ (alt (s : ℂ)⁻¹ (u/s)).eval b⁻¹ ≠ 0`
- [`Ericksen.AppendixJ.LabelFrame.change_twice`](../../lean-appendix-j/AppendixJ/LabelGeneration.lean#L36) · LabelGeneration.lean, line 36 · §G.1.1 (p. 113); §J.1.9 (p. 181); §J.2.1 (p. 182)
  `theorem LabelFrame.change_twice (rev : Bool) : (F.change rev).change rev = F`
- [`Ericksen.AppendixJ.LabelFrame.change_range`](../../lean-appendix-j/AppendixJ/LabelGeneration.lean#L42) · LabelGeneration.lean, line 42 · §G.1.1 (p. 113); §J.1.9 (p. 181); §J.2.1 (p. 182)
  `theorem LabelFrame.change_range (rev : Bool) : (F.change rev).read.range = F.read.range`
- [`Ericksen.AppendixJ.LabelFrame.ddb_mem`](../../lean-appendix-j/AppendixJ/SecondReadings.lean#L36) · SecondReadings.lean, line 36 · §G.1.1 (p. 113); §J.1.9 (p. 181); §J.2.1 (p. 182)
  `theorem LabelFrame.ddb_mem (i j k) : F.D i (F.D j (F.b k)) ∈ F.read.range`
- [`Ericksen.AppendixJ.LabelFrame.dq_mem`](../../lean-appendix-j/AppendixJ/SecondReadings.lean#L21) · SecondReadings.lean, line 21 · §G.1.1 (p. 113); §J.1.9 (p. 181); §J.2.1 (p. 182)
  `theorem LabelFrame.dq_mem (i j) : F.D i (F.q j) ∈ F.read.range`
- [`Ericksen.AppendixJ.Third.two_orders`](../../lean-appendix-j/AppendixJ/ThirdCharts.lean#L55) · ThirdCharts.lean, line 55 · §J.2.1 (p. 182); §J.3.6 (p. 192); §J.5.4 (p. 195); Local theorem J.S3 (p. 193)
  `theorem two_orders (test : OneChart) (full : F.full) (pos : F.positive) (large : 3 < Algebra.trdeg ℂ A) {a b : ℂ} (cyl : F.cyl 2 a b) : direction a b ∈ exceptions F.d`
- [`Ericksen.AppendixJ.LabelFrame.exchange`](../../lean-appendix-j/AppendixJ/CylinderLabels.lean#L31) · CylinderLabels.lean, line 31 · §J.2.1 (p. 182); §J.3.6 (p. 192); §J.7.3 (p. 201); §J.7.4 (p. 202)
  `theorem LabelFrame.exchange (h : F.cyl 2 a b) : (F.change false).cyl 2 (-b) (-a)`

## J22 · How a determinant reaches the tangent space

J.1.9, pp. 181–182 · Two separate comparisons

**Translation.** Triangular polynomial elimination certifies the determinant. Explicit row and column factors identify it with the tangent test.

**Formal scope.** Lean verifies both identifications for the required minors. A determinant calculation alone would not suffice.

- [`Ericksen.AppendixJ.Sweep.whole`](../../lean-appendix-j/AppendixJ/SweepEliminate.lean#L59) · SweepEliminate.lean, line 59 · §J.1.9 (p. 181)
  `theorem whole : (array (X : Polynomial ℤ)).det = value X (pivots (Fin.last 14))`
- [`Ericksen.AppendixJ.Sweep.match_matrix`](../../lean-appendix-j/AppendixJ/SweepProgression.lean#L17) · SweepProgression.lean, line 17 · §J.1.9 (p. 181)
  `theorem match_matrix (u : ℝ) : array u = (matrixOn u).submatrix arrange arrange`
- [`Ericksen.AppendixJ.Radix.actual_minors`](../../lean-appendix-j/AppendixJ/RadixMinors.lean#L59) · RadixMinors.lean, line 59 · §J.1.9 (p. 181)
  `theorem actual_minors : (s*u ≠ 1 → Jet.ordinary s u v w ≠ 0) ∧ (s*u = 1 → Jet.progression s u v w ≠ 0)`
- [`Ericksen.AppendixJ.Radix.direct_matrix`](../../lean-appendix-j/AppendixJ/RadixTangent.lean#L49) · RadixTangent.lean, line 49 · §G.1.1 (p. 113); §J.1.9 (p. 181)
  `theorem direct_matrix {s u v w : ℂ} (sp : SimpleRuler s 1 u) (null : jointNullCenter s u ![1,v,w]) : matrixAt ![s,1,u] (heisenbergState v w) = direct ![s,1,u] (centerHead v w)`
- [`Ericksen.AppendixJ.Radix.ordinary_entries`](../../lean-appendix-j/AppendixJ/RadixMinors.lean#L17) · RadixMinors.lean, line 17 · §J.1.9 (p. 181)
  `theorem ordinary_entries (null : jointNullCenter (s:ℂ) u ![1,v,w]) : Entries s u v w heisenbergOrdinaryRows heisenbergOrdinaryColumns (rowOffSign v w) (colOffSign v w) (offScale s ((s-1)/(u-1)) u) (matrixOff ((s-1)/(u-1)) u)`
- [`Ericksen.AppendixJ.Integration.heisenberg_component_dimension`](../../lean-appendix-j/integration/HeisenbergComponent.lean#L101) · HeisenbergComponent.lean, line 101 · §J.1.9 (p. 181)
  `theorem heisenberg_component_dimension {d : V} {I : Ideal StateRing} (component : I ∈ (paperIdeal d).minimalPrimes) (v w : ℂ) (onComponent : heisenbergState v w ∈ zeroLocus I) (s u : ℝ) (input : HeisenbergMinorInput d v w s u) : ringKrullDim (StateRing ⧸ I) ≤ 3`

## J23 · One good angle has a global use

J.3.6–J.6.2, pp. 192–197 · Fixed sections

**Scope.** Both need an ordinary angle outside the exceptional set. The paper also gives a sharper optional count.

**Formal scope.** Lean proves the bound of 38 per axis. The joint result does not certify the optional reduction to 32.

- [`Ericksen.AppendixJ.Integration.paper_finite_exceptional_set`](../../lean-appendix-j/integration/PaperThird.lean#L72) · PaperThird.lean, line 72 · §J.2.1 (p. 182); §J.3.6 (p. 192); §J.5.4 (p. 195); Local theorem J.S3 (p. 193)
  `theorem paper_finite_exceptional_set {d : Vec 3} (pos : ∀ i, 0 < d i) (lo : d 2 < d 1) (hi : d 1 < d 0) (m : Fin 3) : ∃ S : Finset (Option ℂ), S.card ≤ 38 ∧ ∀ a b : ℂ, Third.mixing m a b ∉ S → pointDimension (paperIdeal d) (cylinderState m a b) (complex_cylinder_in_cone d (ordered_simple pos lo hi) m a b) ≤ 3`
- [`Ericksen.AppendixJ.Angle.two_counts`](../../lean-appendix-j/AppendixJ/AngleSelection.lean#L56) · AngleSelection.lean, line 56 · §J.5.4 (p. 195); Local theorem J.S3 (p. 193)
  `theorem two_counts {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (x1 : x ≠ 1) (y1 : y ≠ 1) (xy : x ≠ y) : ∃ S T : Finset (Option ℂ), S.card ≤ 38 ∧ T.card ≤ 32 ∧ (∀ a, some a ∉ S → success x y a) ∧ (∀ a, some a ∉ T → success x y a ∨ (E3 x y).eval (a^2) = 0)`
- [`Ericksen.AppendixJ.Third.separation`](../../lean-appendix-j/AppendixJ/ThirdOrdinary.lean#L38) · ThirdOrdinary.lean, line 38 · §J.5.4 (p. 195); Local theorem J.S3 (p. 193); §J.5.2 (p. 193); §J.7.2 (p. 201)
  `theorem separation (large : 3 < Algebra.trdeg ℂ (Poly 17 ⧸ I)) : ∃ b : ℂ, cylinderPoint b ∉ zeroLocus I`
- [`Ericksen.AppendixJ.Integration.point_dimension_eq_global`](../../lean-appendix-j/integration/ClosedPointContact.lean#L36) · ClosedPointContact.lean, line 36 · §J.3.6 (p. 192)
  `theorem point_dimension_eq_global {I : Ideal StateRing} [I.IsPrime] {x : Fin 17 → ℂ} (hx : x ∈ zeroLocus I) : pointDimension I x hx = ringKrullDim (StateRing ⧸ I)`
- [`Ericksen.AppendixJ.Normal.corrected_graph`](../../lean-appendix-j/AppendixJ/NormalIteration.lean#L74) · NormalIteration.lean, line 74 · §J.5.2 (p. 193); §J.5.4 (p. 195)
  `theorem corrected_graph (c : Chart s u a) (iv : IsInverse s u a v) : Approx s u a (improve s u a v (tangent s u a))`
- [`Ericksen.AppendixJ.Polar.graph_third`](../../lean-appendix-j/AppendixJ/PolarGraph.lean#L48) · PolarGraph.lean, line 48 · §J.5.2 (p. 193)
  `theorem graph_third (lin : ∀ i, (L i).IsHomogeneous 1) (hz : ∀ i, Z i ∈ vars m) (near : ∀ i, Z i - L i ∈ vars m ^ 2) (hp : p ∈ vars n ^ 2) (y : Fin m → ℂ) : sample 3 y (bind₁ Z p) = sample 3 (eval y ∘ L) p + cross p (eval y ∘ L) (bend Z y)`
- [`Ericksen.AppendixJ.Polar.conic_reading`](../../lean-appendix-j/AppendixJ/PolarConic.lean#L28) · PolarConic.lean, line 28 · §J.5.2 (p. 193)
  `theorem conic_reading (c : Chart s u a) (d : (Angle.D s u).eval (a^2) ≠ 0) (x t : ℂ) : sample 2 (collisionPlane a x t) (restriction c) = (lead s u a*headCoeff s u a)* (x^2+Angle.conicB s u (a^2)*x*t+Angle.conicC s u (a^2)*t^2)`

## J24 · Trading a fixed angle for a moving one

J.S5, p. 200 · A different proof of local isolation

**Different proof.** The paper normalizes a sequence leaving the line. Lean makes the ideal of normal displacements nilpotent.

**Formal scope.** The algebraic argument proves the same isolation with the angle free, without requiring a reduced local ring.

- [`Ericksen.AppendixJ.section_transverse_nilpotent`](../../lean-appendix-j/AppendixJ/SectionRows.lean#L99) · SectionRows.lean, line 99 · Relative section lemma J.S5 (p. 200); §J.7.3 (p. 201); §J.7.4 (p. 202)
  `theorem section_transverse_nilpotent [IsLocalRing B] [IsNoetherianRing B] (c : NormalSection s n) (z : Fin 17 → B) (track : z 0 = 0) (scale : z 1 = 0) (first : measurement c.slots.first z = 0) (second : measurement c.slots.second z = 0) (rows : SectionRows c z (maximalIdeal B)) : IsNilpotent (Ideal.span (Set.range z))`
- [`Ericksen.AppendixJ.section_local_dimension`](../../lean-appendix-j/AppendixJ/SectionDimension.lean#L106) · SectionDimension.lean, line 106 · Relative section lemma J.S5 (p. 200); §J.7.3 (p. 201); §J.7.4 (p. 202)
  `theorem section_local_dimension (c : NormalSection s n) (x : Fin 17 → A) (a : ℂ) (point : maximalIdeal A = Ideal.span (Set.range fun i => x i - algebraMap ℂ A (cylinderPoint a i))) (I : Ideal (MvPolynomial (Fin 17) ℂ)) (component : ∀ p ∈ I, aeval x p = 0) (outside : ∃ b : ℂ, cylinderPoint b ∉ zeroLocus I) (rows : RowsAtSection c x) : ringKrullDim A ≤ 3`
- [`Ericksen.AppendixJ.oversized_forces_line`](../../lean-appendix-j/AppendixJ/SectionComponent.lean#L73) · SectionComponent.lean, line 73 · Relative section lemma J.S5 (p. 200); §J.3.6 (p. 192)
  `theorem oversized_forces_line [I.IsPrime] (large : 3 < Algebra.trdeg ℂ (R ⧸ I)) (data : (∃ b : ℂ, cylinderPoint b ∉ zeroLocus I) → ∃ s n, ∃ c : NormalSection s n, RowsAtSection c (sectionCoordinates I a h)) : ∀ b, cylinderPoint b ∈ zeroLocus I`
- [`Ericksen.AppendixJ.mixing_mem_radical`](../../lean-appendix-j/AppendixJ/AlgebraicContact.lean#L45) · AlgebraicContact.lean, line 45 · Relative section lemma J.S5 (p. 200)
  `theorem mixing_mem_radical {A : Type*} [CommRing A] [Algebra ℂ A] [IsLocalRing A] (J : Ideal A) (α : A) (a : ℂ) (center : α - algebraMap ℂ A a ∈ maximalIdeal A) (p : Polynomial ℂ) (nz : p ≠ 0) (contact : Polynomial.aeval α p ∈ J) : α - algebraMap ℂ A a ∈ J.radical`
- [`Ericksen.AppendixJ.section_free_generate`](../../lean-appendix-j/AppendixJ/SectionRows.lean#L21) · SectionRows.lean, line 21 · Relative section lemma J.S5 (p. 200); §J.7.3 (p. 201); §J.7.4 (p. 202)
  `theorem section_free_generate [IsLocalRing B] [IsNoetherianRing B] (p : SlotPartition s n) (z : Fin 17 → B) (track : z 0 = 0) (scale : z 1 = 0) (first : measurement p.first z = 0) (second : measurement p.second z = 0) (M : Matrix (Fin s) (Fin s) B) (unit : IsUnit M.det) (linear : ∀ i, M.mulVec (z ∘ p.solved) i ∈ Ideal.span (Set.range (z ∘ p.free)) ⊔ maximalIdeal B * Ideal.span (Set.range z)) : Ideal.span (Set.range (z ∘ p.free)) = Ideal.span (Set.range z)`
- [`Ericksen.AppendixJ.section_rows_of_graph`](../../lean-appendix-j/AppendixJ/SectionRows.lean#L68) · SectionRows.lean, line 68 · Relative section lemma J.S5 (p. 200); §J.7.3 (p. 201); §J.7.4 (p. 202)
  `theorem section_rows_of_graph (c : NormalSection s n) (z : Fin 17 → B) (m : Ideal B) (centered : Ideal.span (Set.range z) ≤ m) (M : Matrix (Fin s) (Fin s) B) (unit : IsUnit M.det) (graph : Fin s → B) (graphMem : ∀ i, graph i ∈ Ideal.span (Set.range (z ∘ c.slots.free))) (error : ∀ i, M.mulVec ((z ∘ c.slots.solved) - graph) i ∈ Ideal.span (Set.range z)^3) (Q : Set (MvPolynomial (Fin n) ℂ)) (powers : PowerWitness Q c.readings c.powers) (jets : ∀ q ∈ Q, q.IsHomogeneous 2 ∧ ∃ (p : MvPolynomial (Fin s ⊕ Fin n) B) (P : MvPolynomial (Fin n) B), aeval (Sum.elim (z ∘ c.slots.solved) (z ∘ c.slots.free)) p = 0 ∧ eval (z ∘ c.slots.free) P = aeval (Sum.elim graph (z ∘ c.slots.free)) p ∧ P - MvPolynomial.map (algebraMap ℂ B) q ∈ jetError m n 2) : SectionRows c z m`
- [`Ericksen.AppendixJ.isolate_relative_contact`](../../lean-appendix-j/AppendixJ/RelativeContact.lean#L12) · RelativeContact.lean, line 12 · Relative section lemma J.S5 (p. 200)
  `theorem isolate_relative_contact {ι E : Type*} [TopologicalSpace E] [Zero E] (L : ι → Polynomial ℂ) (I : Ideal (MvPolynomial ι ℂ)) (S : Set (ℂ × E)) (a : ℂ) (ordinary : ∃ u : ℂ, ∃ f ∈ I, eval (fun i => (L i).eval u) f ≠ 0) (onLine : ∀ u : ℂ, (u, (0 : E)) ∈ S → ∀ f ∈ I, eval (fun i => (L i).eval u) f = 0) (normal : ∀ᶠ z : ℂ × E in 𝓝 (a, 0), z ∈ S → z.2 = 0) : ∀ᶠ z : ℂ × E in 𝓝 (a, 0), z ∈ S → z = (a, 0)`

## J25 · Which normal equations survive?

J.2.9 and J.7, pp. 188, 201–202 · Exceptional contact

**Scope.** Both use angle-dependent cancellations before specialization. Some pivots and exceptional charts differ.

**Formal scope.** Lean verifies the selected sections and powers needed for the bound. Individual printed row choices may differ.

- [`Ericksen.AppendixJ.Plus.relative`](../../lean-appendix-j/AppendixJ/PlusSection.lean#L54) · PlusSection.lean, line 54 · Relative section lemma J.S5 (p. 200); §J.7.3 (p. 201)
  `theorem relative : Relative s u a positive`
- [`Ericksen.AppendixJ.Minus.progression_section`](../../lean-appendix-j/AppendixJ/MinusSections.lean#L32) · MinusSections.lean, line 32 · Relative section lemma J.S5 (p. 200); §J.7.3 (p. 201)
  `theorem progression_section (spec : Angle.Simple s u) (eq : s = u^2) (e : a^2 = Third.rankValue s u) (good : a^2 ≠ 11) (q : Comparison s u a) : Relative s u a minusCollisionSection`
- [`Ericksen.AppendixJ.Exact.finite_hit`](../../lean-appendix-j/AppendixJ/ExactLines.lean#L39) · ExactLines.lean, line 39 · Theorem J.S2 (p. 189); §J.3.6 (p. 192); Relative section lemma J.S5 (p. 200); §J.7.3 (p. 201)
  `theorem finite_hit {a : ℂ} (nz : a ≠ 0) (good : a^2 ≠ 11) (hit : cylinderPoint a ∈ zeroLocus F.relations) : surviving (F.d 0/F.d 1) (F.d 2/F.d 1) (a^2)`
- [`Ericksen.AppendixJ.Minus.open_section`](../../lean-appendix-j/AppendixJ/MinusSections.lean#L24) · MinusSections.lean, line 24 · Relative section lemma J.S5 (p. 200); §J.7.3 (p. 201)
  `theorem open_section (spec : Angle.Simple s u) (pos : 0 < s) (off : s ≠ u^2) (e : a^2 = Third.rankValue s u) (q : Comparison s u a) : Relative s u a minusSection`
- [`Ericksen.AppendixJ.Exact.reciprocal`](../../lean-appendix-j/AppendixJ/ExactLines.lean#L51) · ExactLines.lean, line 51 · Theorem J.S2 (p. 189); §J.3.6 (p. 192); Relative section lemma J.S5 (p. 200); §J.7.3 (p. 201)
  `theorem reciprocal {a b : ℂ} (cyl : F.cyl 2 a b) (nb : b ≠ 0) (pole : (a/b)^2 = 11) : False`
- [`Ericksen.AppendixJ.Third.finite_contact`](../../lean-appendix-j/AppendixJ/ThirdOrdinary.lean#L42) · ThirdOrdinary.lean, line 42 · §J.5.4 (p. 195); Local theorem J.S3 (p. 193); §J.5.2 (p. 193); §J.7.2 (p. 201)
  `theorem finite_contact (large : 3 < Algebra.trdeg ℂ (Poly 17 ⧸ I)) : {b : ℂ | cylinderPoint b ∈ zeroLocus I}.Finite`

## J26 · The endpoints and the last collision

J.6.5, J.7.4, K, pp. 199, 202, 204 · The finite list

**Scope.** Both proofs separate the endpoints from a possible collision. Lean counts the remaining points explicitly.

**Formal scope.** The formal endpoint tests dispose of six. Only a geometric progression needs the last two points.

- [`Ericksen.AppendixJ.Integration.section_sample_count`](../../lean-appendix-j/integration/PaperExact.lean#L18) · PaperExact.lean, line 18 · Theorem 16.1 (p. 50); Theorem J.S1 (p. 175); Theorem J.S2 (p. 189); §J.3.6 (p. 192); Relative section lemma J.S5 (p. 200); §J.7.3 (p. 201)
  `theorem section_sample_count : (sectionSamples d).card = if (d 2 / d 1)*(d 0 / d 1) = 1 then 8 else 6`
- [`Ericksen.AppendixJ.Integration.dimension_iff_samples`](../../lean-appendix-j/integration/PaperExact.lean#L58) · PaperExact.lean, line 58 · Theorem 16.1 (p. 50); Theorem J.S1 (p. 175); Theorem J.S2 (p. 189); §J.3.6 (p. 192); Relative section lemma J.S5 (p. 200); §J.7.3 (p. 201)
  `theorem dimension_iff_samples : DimensionBound d ↔ ∀ x ∈ sectionSamples d, ∀ hx : x ∈ zeroLocus (paperIdeal d), pointDimension (paperIdeal d) x hx ≤ 3`
- [`Ericksen.AppendixJ.Unmixed.component_bound`](../../lean-appendix-j/AppendixJ/UnmixSections.lean#L101) · UnmixSections.lean, line 101 · §J.7.4 (p. 202); §J.3.6 (p. 192); Relative section lemma J.S5 (p. 200)
  `theorem component_bound (hs : 0 < s) (hu : 0 < u) (s1 : s ≠ 1) (u1 : u ≠ 1) (su : s ≠ u) {I : Ideal P} [I.IsPrime] (inc : finiteIdeal (ascending s u) ≤ I) (hit : cylinderPoint 0 ∈ zeroLocus I) (outside : ∃ b : ℂ, cylinderPoint b ∉ zeroLocus I) : Algebra.trdeg ℂ (P ⧸ I) ≤ 3`
- [`Ericksen.AppendixJ.Unmixed.available`](../../lean-appendix-j/AppendixJ/UnmixSections.lean#L63) · UnmixSections.lean, line 63 · §J.7.4 (p. 202); Relative section lemma J.S5 (p. 200)
  `theorem available (hs : 0 < s) (hu : 0 < u) (s1 : s ≠ 1) (u1 : u ≠ 1) (su : s ≠ u) : Relative s u 0 endpointFirst ∨ Relative s u 0 endpointSecond ∨ Relative s u 0 endpointThird ∨ (s = 2*u-1 ∧ Relative s u 0 endpointGap)`
- [`Ericksen.AppendixJ.Exact.through_point`](../../lean-appendix-j/AppendixJ/ExactLines.lean#L104) · ExactLines.lean, line 104 · Theorem J.S2 (p. 189); §J.3.6 (p. 192); Relative section lemma J.S5 (p. 200); §J.7.3 (p. 201)
  `theorem through_point (hit : cylinderState m a b ∈ zeroLocus I) (off : Third.mixing m a b ∉ axes ![(s:ℂ),1,(u:ℂ)] m) : Algebra.trdeg ℂ (P ⧸ I) ≤ 3`

## J27 · Two quartics in place of three

J.6.5, p. 199 · A genuinely different witness

**Different proof.** Lean keeps the mixed quartic and replaces two separate axis tests with a single quartic valid on both axes.

**Formal scope.** Lean proves the same isolation. Its two witnesses bypass the exceptional denominators of the printed three-test calculation.

- [`Ericksen.AppendixJ.Axial.separates`](../../lean-appendix-j/AppendixJ/AxialSeparation.lean#L39) · AxialSeparation.lean, line 39 · §J.6.5 (p. 199); §J.3.6 (p. 192)
  `theorem separates (hu : 0 < u) (ua : (u:ℂ)*a^2 = -1) (e : G.tangent = Pivot.tangent s u a) (hm : ∀ z ∈ mixed, Matches (G.jet 3) a plane z.2) (ha : ∀ z ∈ axes, Matches (G.jet 3) a onAxes z.2) : Plus.BinaryTest s u a`
- [`Ericksen.AppendixJ.Axial.axes_nonzero`](../../lean-appendix-j/AppendixJ/AxialPositive.lean#L46) · AxialPositive.lean, line 46 · §J.6.5 (p. 199); Table 26 (p. 199)
  `theorem axes_nonzero (hu : 0 < u) (ua : (u:ℂ)*a^2 = -1) : axesFactor.read a 0 ≠ 0`
- [`Ericksen.AppendixJ.Contact.local_bound`](../../lean-appendix-j/AppendixJ/ClaspCollision.lean#L55) · ClaspCollision.lean, line 55 · §J.6.5 (p. 199); §J.3.6 (p. 192)
  `theorem local_bound (spec : Angle.Simple s u) (hu : 0 < u) (eq : s = u^2) (ua : (u:ℂ)*a^2 = -1) {I : Ideal (Poly 17)} [I.IsPrime] (inc : finiteIdeal (ascending s u) ≤ I) (hit : cylinderPoint a ∈ zeroLocus I) : Algebra.trdeg ℂ (Poly 17 ⧸ I) ≤ 3`
- [`Ericksen.AppendixJ.Contact.all_cubics`](../../lean-appendix-j/AppendixJ/ClaspCollision.lean#L19) · ClaspCollision.lean, line 19 · §J.6.5 (p. 199); §J.2.9 (p. 188)
  `theorem all_cubics (i : Fin 21) (h : outstanding i) : VerifiedAt (source i) 3 (source i).cubic`
- [`Ericksen.AppendixJ.Contact.values`](../../lean-appendix-j/AppendixJ/ClaspCollision.lean#L33) · ClaspCollision.lean, line 33 · §J.6.5 (p. 199); §J.2.9 (p. 188)
  `theorem values (b : Place s u a) (H : PivotGraph s u a) : OpenValues H`
- [`Ericksen.AppendixJ.Axial.pivot_graph`](../../lean-appendix-j/AppendixJ/AxialApproximation.lean#L16) · AxialApproximation.lean, line 16 · §J.6.5 (p. 199); §J.2.9 (p. 188)
  `theorem pivot_graph (c : Plus.Domain s u a) (loss : Pivot.r s u a = -1) : ∃ H : PivotGraph s u a, H.tangent = Pivot.tangent s u a`

## J28 · Returning from the section to the cone

J.S1–J.S5 and K, pp. 175–205 · Dependency and limits

**Scope.** The proofs meet at the same dimension bound, even where the local tests differ.

**Formal scope.** The joint project proves the bound and uses it in the classification. The general regularity input remains separate.

- [`Ericksen.AppendixJ.Contact.dimension`](../../lean-appendix-j/AppendixJ/ClaspFinish.lean#L34) · ClaspFinish.lean, line 34 · Theorem J.S1 (p. 175); §J.2.9 (p. 188); Theorem J.S2 (p. 189); Relative section lemma J.S5 (p. 200); Theorem 16.1 (p. 50); §J.1.9 (p. 181)
  `theorem dimension {W : Ideal (Poly 17)} {B : Matrix (Fin 17) (Fin 3) (Poly 17)} (H : InvariantData W B) (hs : 1 < s) (hu : 0 < u) (lo : u < 1) (co : ∀ x ∈ zeroLocus W, x ≠ 0 → SpatialCoframe s u x (B.map (eval x))) : Algebra.trdeg ℂ (Poly 17 ⧸ W) ≤ 3`
- [`Ericksen.AppendixJ.Integration.ordered_dimension_from_endpoint_sections`](../../lean-appendix-j/integration/PaperExact.lean#L92) · PaperExact.lean, line 92 · Theorem 16.1 (p. 50); Theorem J.S1 (p. 175); §J.7.4 (p. 202); §J.7.3 (p. 201); §J.6.5 (p. 199)
  `theorem ordered_dimension_from_endpoint_sections (data : Exact.Tasks) : ∀ e : Vec 3, (∀ i, 0 < e i) → e 2 < e 1 → e 1 < e 0 → (∏ i, e i) = 1 → DimensionBound e`
- [`Ericksen.AppendixJ.Integration.finite_classification`](../../lean-appendix-j/integration/PaperClassification.lean#L74) · PaperClassification.lean, line 74 · Theorem 10.1 (p. 34); Theorem 16.1 (p. 50); Theorem J.S1 (p. 175)
  `theorem finite_classification : finiteUniversal e x ↔ finiteListedGerm e x`
- [`Ericksen.AppendixJ.Contact.sections`](../../lean-appendix-j/AppendixJ/ClaspFinish.lean#L13) · ClaspFinish.lean, line 13 · §J.7.4 (p. 202); §J.7.3 (p. 201); §J.6.5 (p. 199); Relative section lemma J.S5 (p. 200)
  `theorem sections : Exact.Tasks := all_sections task`
- [`Ericksen.AppendixJ.Unordered.component_any_labels`](../../lean-appendix-j/AppendixJ/AnyLabels.lean#L19) · AnyLabels.lean, line 19 · Theorem J.S1 (p. 175); Theorem J.S2 (p. 189); §J.1.9 (p. 181); §J.3.6 (p. 192)
  `theorem component_any_labels (q : I ∈ W.minimalPrimes) : Algebra.trdeg ℂ (P ⧸ I) ≤ 3`
- [`Ericksen.AppendixJ.Integration.fixed_classification`](../../lean-appendix-j/integration/PaperClassification.lean#L26) · PaperClassification.lean, line 26 · Theorem 10.1 (p. 34); §12 (p. 41); Theorem 16.1 (p. 50)
  `theorem fixed_classification (c : Chart) (fixed : ¬tracePairVariesAt c) : incompressible c ↔ listed c`

