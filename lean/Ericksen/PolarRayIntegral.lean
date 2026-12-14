import Ericksen.DependentCylinderFamily
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase MeasureTheory

/-- The logarithmic derivative of a nonvanishing plane field along the
straight line from the origin to the marked point. -/
def polarRayDerivative (F : P → ℂ) (x : P) (t : ℝ) : ℂ :=
  fderiv ℝ F (t • x) x / F (t • x)

/-- The logarithmic ray integrand depends jointly continuously on the
endpoint and time when the ambient field is nonvanishing and C¹. -/
theorem polar_ray_derivative_continuous {F : P → ℂ}
    (reg : ContDiff ℝ 1 F) (nz : ∀ x,F x ≠ 0) :
    Continuous (Function.uncurry (polarRayDerivative F)) := by
  have ray : Continuous (fun p : P × ℝ => p.2 • p.1) := continuous_snd.smul continuous_fst
  exact (((reg.continuous_fderiv le_rfl).comp ray).clm_apply continuous_fst).div
    (reg.continuous.comp ray) (fun p => nz _)

/-- Integrating the logarithmic derivative along each ray produces a
single continuous logarithm on the entire Cartesian parameter plane. -/
theorem plane_continuous_ray_log {F : P → ℂ} (reg : ContDiff ℝ 1 F) (nz : ∀ x,F x ≠ 0) :
    ∃ L : P → ℂ,Continuous L ∧ ∀ x,Complex.exp (L x)=F x := by
  let g := polarRayDerivative F
  let J (x : P) (s : ℝ) := ∫ t in (0:ℝ)..s,g x t
  have cg := polar_ray_derivative_continuous reg nz
  have cJ : Continuous (fun x => J x 1) := by
    have h := continuous_parametric_integral_of_continuous (μ:=volume) cg (isCompact_Icc (a:=(0:ℝ)) (b:=1))
    simpa only [J,intervalIntegral.integral_of_le zero_le_one,integral_Icc_eq_integral_Ioc] using h
  refine ⟨fun x => Complex.log (F 0)+J x 1,continuous_const.add cJ,?_⟩
  intro x
  have ct : Continuous (g x) := cg.comp (continuous_const.prodMk continuous_id)
  have dJ (s : ℝ) : HasDerivAt (J x) (g x s) s :=
    intervalIntegral.integral_hasDerivAt_right (ct.intervalIntegrable _ _)
      ct.aestronglyMeasurable.stronglyMeasurableAtFilter ct.continuousAt
  have dF (s : ℝ) : HasDerivAt (fun t : ℝ => F (t • x)) (fderiv ℝ F (s • x) x) s := by
    simpa only [id_eq,one_smul] using
      ((reg.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).smul_const x))
  let u (s : ℝ) := F (s • x) * Complex.exp (-J x s)
  have du (s : ℝ) : HasDerivAt u 0 s := by
    have d := (dF s).mul (dJ s).neg.cexp
    convert d using 1
    dsimp [g,polarRayDerivative]; field_simp [nz (s • x)]; ring
  have same := is_const_of_deriv_eq_zero (fun s => (du s).differentiableAt) (fun s => (du s).deriv) 1 0
  change u 1=u 0 at same
  simp only [u,one_smul,zero_smul,J,intervalIntegral.integral_same,neg_zero,Complex.exp_zero,mul_one] at same
  rw [Complex.exp_add,Complex.exp_log (nz 0),←same]
  change F x * Complex.exp (-J x 1) * Complex.exp (J x 1)=F x
  rw [mul_assoc,←Complex.exp_add,neg_add_cancel,Complex.exp_zero,mul_one]

/-- Any continuous logarithm of a real analytic complex field is real
analytic. Near the mark, the logarithm of the normalized field is taken
in the slit plane about one. -/
theorem analyticAt_continuous_log {F L : P → ℂ} {x : P} (an : AnalyticAt ℝ F x)
    (ct : ContinuousAt L x) (lift : ∀ᶠ y in 𝓝 x,Complex.exp (L y)=F y) : AnalyticAt ℝ L x := by
  have px : F x≠0 := lift.self_of_nhds ▸ Complex.exp_ne_zero _
  let d (y : P) := L y-L x
  have cd : ContinuousAt (fun y => (d y).im) x :=
    Complex.continuous_im.continuousAt.comp (ct.sub continuousAt_const)
  have band : ∀ᶠ y in 𝓝 x,(d y).im∈Ioo (-Real.pi) Real.pi := cd.eventually <|
    Ioo_mem_nhds (by simpa [d] using neg_lt_zero.mpr Real.pi_pos) (by simpa [d] using Real.pi_pos)
  have normalized : AnalyticAt ℝ (fun y => F y / F x) x := an.div analyticAt_const px
  have clog := (analyticAt_clog (z:=F x/F x) (by rw [div_self px];exact Complex.one_mem_slitPlane)).restrictScalars (𝕜:=ℝ)
  apply (analyticAt_const (v:=L x) |>.add (clog.comp (f:=fun y => F y/F x) normalized)).congr
  filter_upwards [lift,band] with y hy interval
  have eq : Complex.exp (d y)=F y/F x := by dsimp [d]; rw [Complex.exp_sub,hy,lift.self_of_nhds]
  change L x + Complex.log (F y/F x)=L y
  rw [←eq,Complex.log_exp interval.1 interval.2.le]
  dsimp [d]; abel

end
end Ericksen.Plane.CylinderModes
