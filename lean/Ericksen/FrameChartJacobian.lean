import Ericksen.RadialFlowDerivative

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix

/-- Local parameter plane of a two-dimensional orbit. -/
abbrev OrbitPlane := Fin 2 → ℝ

/-- Basis directions used to read the radial and axial columns of a chart frame. -/
def chartBasis (i : Fin 2) : OrbitPlane := (Pi.basisFun ℝ (Fin 2)) i

/-- The diagonal transport on coefficients of the ordered radial–axial frame. -/
def axialFrameScale (c : ℝ) : OrbitPlane →L[ℝ] OrbitPlane :=
  (Matrix.toLin' (Matrix.diagonal ![1,c])).toContinuousLinearMap

/-- Absolute density of the area taking value one on the ordered frame. -/
def chartFrameDensity (A : OrbitPlane →L[ℝ] OrbitPlane) : ℝ := |A.det|⁻¹

theorem axial_frame_scale_basis (c : ℝ) (i : Fin 2) :
    axialFrameScale c (chartBasis i) = (![1,c] i) • chartBasis i := by
  funext j
  change (Matrix.toLin' (Matrix.diagonal ![1,c]) (chartBasis i)) j = _
  rw [Matrix.toLin'_apply,Matrix.mulVec_diagonal]
  by_cases h : i = j
  · subst j; rfl
  · simp [chartBasis,Pi.basisFun_apply,Pi.single_eq_of_ne (Ne.symm h)]

theorem axial_frame_scale_det (c : ℝ) : (axialFrameScale c).det = c := by
  change LinearMap.det (Matrix.toLin' (Matrix.diagonal ![1,c])) = c
  simp [LinearMap.det_toLin',Matrix.det_diagonal,Fin.prod_univ_two]

/-- Coordinate frame transport gives the Jacobian of the normalized area
density, independent of the orientations of the two chart systems. -/
theorem frame_density_jacobian (A B L : OrbitPlane →L[ℝ] OrbitPlane) (c : ℝ) (hc : 0 ≤ c)
    (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (columns : ∀ i : Fin 2, L (A (chartBasis i)) = (![1,c] i) • B (chartBasis i)) :
    |L.det| * chartFrameDensity B = c * chartFrameDensity A := by
  have same : L.toLinearMap.comp A.toLinearMap = B.toLinearMap.comp (axialFrameScale c).toLinearMap := by
    apply (Pi.basisFun ℝ (Fin 2)).ext
    intro i
    change L (A (chartBasis i)) = B (axialFrameScale c (chartBasis i))
    rw [axial_frame_scale_basis,map_smul,columns]
  have det := congrArg LinearMap.det same
  rw [LinearMap.det_comp,LinearMap.det_comp] at det
  change L.det * A.det = B.det * (axialFrameScale c).det at det
  rw [axial_frame_scale_det] at det
  have absEq := congrArg abs det
  simp only [abs_mul,abs_of_nonneg hc] at absEq
  unfold chartFrameDensity
  field_simp [abs_ne_zero.mpr ha,abs_ne_zero.mpr hb]
  linarith

/-- Differentiate the change-of-chart identity on a neighborhood. An
injective target parametrization derivative recovers the two coordinate
columns from transport of the corresponding ambient vectors. -/
theorem embedded_chart_jacobian {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F G : OrbitPlane → E) (P : E → E) (f : OrbitPlane → OrbitPlane) (x : OrbitPlane)
    (DF DG : OrbitPlane →L[ℝ] E) (DP : E →L[ℝ] E) (D A B : OrbitPlane →L[ℝ] OrbitPlane)
    (dF : HasFDerivAt F DF x) (dG : HasFDerivAt G DG (f x)) (dP : HasFDerivAt P DP (F x))
    (df : HasFDerivAt f D x) (germ : G ∘ f =ᶠ[𝓝 x] P ∘ F)
    (inj : Function.Injective DG) (c : ℝ) (hc : 0 ≤ c) (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (frame : ∀ i : Fin 2, DP (DF (A (chartBasis i))) = (![1,c] i) • DG (B (chartBasis i))) :
    |D.det| * chartFrameDensity B = c * chartFrameDensity A := by
  have chain := (dG.comp x df).unique ((dP.comp x dF).congr_of_eventuallyEq germ)
  apply frame_density_jacobian A B D c hc ha hb
  intro i
  apply inj
  rw [map_smul,←frame]
  exact DFunLike.congr_fun chain (A (chartBasis i))

/-- For actual radial time-b maps, the chart factor follows from the ODE
and bracket. The last two hypotheses identify chart columns with the
radial and axial fields at the source and target marks. -/
theorem radial_chart_density {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : ℝ × E → E) (R Z : E → E) (F G : OrbitPlane → E) (f : OrbitPlane → OrbitPlane)
    (x : OrbitPlane) (b : ℝ) (hb : 0 ≤ b) (hr : ContDiff ℝ 1 R) (hz : Differentiable ℝ Z)
    (reg : ∀ t ∈ Icc 0 b, ContDiffAt ℝ 2 P (t,F x))
    (ode : ∀ t ∈ Icc 0 b, ∀ᶠ y in 𝓝 (F x), HasDerivAt (fun s => P (s,y)) (R (P (t,y))) t)
    (base : (fun y => P (0,y)) =ᶠ[𝓝 (F x)] id)
    (bracket : ∀ t ∈ Icc 0 b, fderiv ℝ Z (P (t,F x)) (R (P (t,F x))) -
      fderiv ℝ R (P (t,F x)) (Z (P (t,F x))) = Z (P (t,F x)))
    (DF DG : OrbitPlane →L[ℝ] E) (D A B : OrbitPlane →L[ℝ] OrbitPlane)
    (dF : HasFDerivAt F DF x) (dG : HasFDerivAt G DG (f x)) (df : HasFDerivAt f D x)
    (germ : G ∘ f =ᶠ[𝓝 x] (fun y => P (b,y)) ∘ F) (inj : Function.Injective DG)
    (aNonzero : A.det ≠ 0) (bNonzero : B.det ≠ 0)
    (source : ∀ i, DF (A (chartBasis i)) = ![R (F x),Z (F x)] i)
    (target : ∀ i, DG (B (chartBasis i)) = ![R (G (f x)),Z (G (f x))] i) :
    |D.det| * chartFrameDensity B = Real.exp (-b) * chartFrameDensity A := by
  have transport := radial_flow_derivative_transport P R Z (F x) b hb hr hz reg ode base bracket
  have dP := (flow_space_hasFDerivAt P b (F x) ((reg b ⟨hb,le_rfl⟩).differentiableAt (by norm_num))).differentiableAt.hasFDerivAt
  apply embedded_chart_jacobian F G _ f x DF DG _ D A B dF dG dP df germ inj _ (Real.exp_pos _).le aNonzero bNonzero
  intro i
  rw [source,target,show G (f x) = P (b,F x) from germ.self_of_nhds]
  fin_cases i
  · simpa using transport.1
  · simpa using transport.2

end
end Ericksen.Plane
