import Ericksen.PolarAlignedProjectorForce

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped ContDiff

/-- Spherical unit-section labels, extended to ordinary real coordinates
so that the derivatives in each of the two variables are unambiguous. -/
def poleSectionLabel (u φ : ℝ) : V := ![Real.log (Real.sin u),φ,Real.cos u]

/-- Restriction of one global developed pressure to the lifted spherical section. -/
def poleSectionPressure (P : V→ℝ) (u φ : ℝ) : ℝ :=P (poleSectionLabel u φ)

/-- Along any differentiable label curve a developed pressure differentiates
by evaluating the physical force on the true Cartesian velocity. -/
theorem pole_pressure_curve_derivative (P : V→ℝ) (A : V →L[ℝ] ℝ) {γ : ℝ→V} {u : ℝ} {v : V}
    (dp : HasFDerivAt P (A.comp (fderiv ℝ tubeLogPosition (γ u))) (γ u))
    (path : DifferentiableAt ℝ γ u) (vel : HasDerivAt (tubeLogPosition ∘ γ) v u) :
    HasDerivAt (P ∘ γ) (A v) u := by
  have tangent:=path.hasDerivAt
  have eq:=((tube_log_position_smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u tangent).unique vel
  exact (dp.comp_hasDerivAt u tangent).congr_deriv (congrArg A eq)

/-- Actual signed first derivatives of the pressure on a meridian and
a parallel. The latter contains one full factor of cylindrical radius. -/
theorem pole_section_pressure_derivatives (P : V→ℝ) (A : V →L[ℝ] ℝ) {u φ : ℝ} (ps : 0<Real.sin u)
    (dp : HasFDerivAt P (A.comp (fderiv ℝ tubeLogPosition (poleSectionLabel u φ))) (poleSectionLabel u φ)) :
    HasDerivAt (fun b=>poleSectionPressure P b φ)
      (A ![Real.cos u*Real.cos φ,Real.cos u*Real.sin φ,-Real.sin u]) u ∧
    HasDerivAt (poleSectionPressure P u) (A (Real.sin u • tubeAngularUnit φ)) φ := by
  have path : DifferentiableAt ℝ (fun b=>poleSectionLabel b φ) u:=by
    apply differentiableAt_pi.mpr;intro j;fin_cases j
    · exact (Real.differentiableAt_sin.log ps.ne')
    · exact differentiableAt_const _
    · exact Real.differentiableAt_cos
  have sphere : HasDerivAt (fun b : ℝ=>(![Real.sin b*Real.cos φ,Real.sin b*Real.sin φ,Real.cos b]:V))
      ![Real.cos u*Real.cos φ,Real.cos u*Real.sin φ,-Real.sin u] u:=by
    apply hasDerivAt_pi.mpr;intro j;fin_cases j
    · exact (Real.hasDerivAt_sin u).mul_const _
    · exact (Real.hasDerivAt_sin u).mul_const _
    · exact Real.hasDerivAt_cos u
  have eq : (tubeLogPosition ∘ fun b=>poleSectionLabel b φ) =ᶠ[𝓝 u] fun b=>
      (![Real.sin b*Real.cos φ,Real.sin b*Real.sin φ,Real.cos b]:V):=by
    filter_upwards [Real.continuous_sin.continuousAt.eventually (Ioi_mem_nhds ps)] with b hb
    simp [poleSectionLabel,tubeLogPosition,cyl,Real.exp_log (show 0<Real.sin b from hb)]
  refine ⟨pole_pressure_curve_derivative P A dp path (sphere.congr_of_eventuallyEq eq),?_⟩
  have id : ∀ b,poleSectionLabel u b=polarPrismLabel 1 1 (b,Real.sin u,Real.cos u):=by
    intro b;simp [poleSectionLabel,polarPrismLabel]
  rw [id] at dp
  change HasDerivAt (fun b=>P (poleSectionLabel u b)) _ φ
  simpa only [poleSectionPressure,id,one_mul] using
    polar_prism_pressure_velocity P A 1 1 φ (Real.sin u) (Real.cos u) (by simpa using ps) dp

/-- One global pressure at any chosen anchor. On the same cap its shell
derivatives are bounded in latitude and bounded by a constant times radius in longitude. -/
theorem pole_aligned_pressure_section_rates {d c q U spinRate S e i t K} {g : DevelopedPolarFamily d c q U spinRate S}
    (h : PoleAlignedForceBound g e i t K) (o : V) :
    ∃ P : V→ℝ,P o=0 ∧ (∀ x,HasFDerivAt P
       ((forceForm (materialProjectorStress d (placed (g.frame x).chart) i) (tubeLogPosition x)).comp
         (fderiv ℝ tubeLogPosition x)) x) ∧
      ∀ z : poleSide e,poleSideRadius z≤t → let u:=z.val.val.1;let φ:=z.val.val.2
        DifferentiableAt ℝ (fun b=>poleSectionPressure P b φ) u ∧ DifferentiableAt ℝ (poleSectionPressure P u) φ ∧
        |deriv (fun b=>poleSectionPressure P b φ) u|≤3*K ∧
        |deriv (poleSectionPressure P u) φ|≤3*K*poleSideRadius z := by
  obtain ⟨P,zero,dp⟩:=developed_polar_pressure g i o
  refine ⟨P,zero,dp,?_⟩;intro z small u φ
  let x:=poleSectionLabel u φ
  let T:=materialProjectorStress d (placed (g.frame x).chart) i
  let A:=forceForm T (tubeLogPosition x)
  have ps : 0<Real.sin u:=Real.sin_pos_of_pos_of_lt_pi z.val.property.1.1 z.val.property.1.2
  obtain ⟨mu,ph⟩:=pole_section_pressure_derivatives P A ps (dp x)
  have est (v : V) (hd : ∀ j,|v j|≤1) : |A v|≤3*K:=by
    rw [show A v=dot (divergence T (tubeLogPosition x)) v from forceForm_eval ..]
    calc
      _ ≤ ∑ j,|divergence T (tubeLogPosition x) j*v j|:=Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin 3,K:=Finset.sum_le_sum fun j _=>by
        rw [abs_mul];exact (mul_le_of_le_one_right (abs_nonneg _) (hd j)).trans (h z small j)
      _ = _:=by simp
  refine ⟨mu.differentiableAt,ph.differentiableAt,?_,?_⟩
  · rw [mu.deriv];apply est;intro j;fin_cases j
    · exact (abs_mul ..).trans_le ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (Real.abs_cos_le_one _))
    · exact (abs_mul ..).trans_le ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans (Real.abs_cos_le_one _))
    · simpa using Real.abs_sin_le_one u
  · have ang:=est (tubeAngularUnit φ) (fun j=>by fin_cases j <;> simp [tubeAngularUnit,Real.abs_sin_le_one,Real.abs_cos_le_one])
    rw [ph.deriv,map_smul,smul_eq_mul,abs_mul,abs_of_pos ps,mul_comm]
    exact mul_le_mul_of_nonneg_right ang ps.le

end
end Ericksen.Plane.Dilation
