import Ericksen.PhysicalLegendreExtension

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- Derivative of the signed quotient t / sqrt(mu + b*t²), allowing
either sign of mu provided the measured norm is positive. -/
theorem signed_norm_quotient_rate (μ b t : ℝ) (pos : 0<μ+b*t^2) :
    HasDerivAt (fun s : ℝ=>s/Real.sqrt (μ+b*s^2)) (μ/(Real.sqrt (μ+b*t^2))^3) t := by
  have normRate : HasDerivAt (fun s : ℝ=>μ+b*s^2) (2*b*t) t := by
    convert (((hasDerivAt_pow 2 t).const_mul b).const_add μ) using 1; ring
  have root:=normRate.sqrt pos.ne'
  convert (hasDerivAt_id t).div root (Real.sqrt_pos.mpr pos).ne' using 1
  field_simp [(Real.sqrt_pos.mpr pos).ne']
  set R:=Real.sqrt (μ+b*t^2)
  have m : μ=R^2-b*t^2 := by nlinarith only [Real.sq_sqrt pos.le,show R^2=μ+b*t^2 from Real.sq_sqrt pos.le]
  rw [m];ring

/-- Pull back both derivatives of the inverse squared norm along its
actual signed latitude. With a quadratic forward norm and the volume
equation its second derivative is the constant -2*b*mu/lambda². -/
theorem paired_quadratic_readings {M y : ℝ→ℝ} {μ b κ x : ℝ} (k : κ≠0)
    (pos : 0<μ+b*x^2) (sm : ContDiffAt ℝ 2 M (y x))
    (vol : ∀ᶠ t in 𝓝 x,HasDerivAt y (κ/(Real.sqrt (μ+b*t^2))^3) t)
    (recip : (fun t=>M (y t)) =ᶠ[𝓝 x] fun t=>(μ+b*t^2)⁻¹) :
    ∀ᶠ t in 𝓝 x,deriv M (y t)=(-2*b/κ)*(t/Real.sqrt (μ+b*t^2)) ∧
      deriv (deriv M) (y t)= -2*b*μ/κ^2 := by
  have near := (vol.self_of_nhds.continuousAt.tendsto.eventually (sm.eventually (by decide)))
  have good : ∀ᶠ t in 𝓝 x,0<μ+b*t^2 := (show ContinuousAt (fun t : ℝ=>μ+b*t^2) x by fun_prop).eventually (Ioi_mem_nhds pos)
  have one : (fun t=>deriv M (y t)) =ᶠ[𝓝 x] fun t=>(-2*b/κ)*(t/Real.sqrt (μ+b*t^2)) := by
    filter_upwards [vol,near,good,recip.eventually_nhds] with t dy mt hp eq
    have n : HasDerivAt (fun s : ℝ=>μ+b*s^2) (2*b*t) t := by
      convert (((hasDerivAt_pow 2 t).const_mul b).const_add μ) using 1; ring
    have val:=((mt.differentiableAt (by decide)).hasDerivAt.comp t dy).unique ((n.inv hp.ne').congr_of_eventuallyEq eq)
    set R:=Real.sqrt (μ+b*t^2)
    have sq : R^2=μ+b*t^2 := Real.sq_sqrt hp.le
    have nz : R≠0 := (Real.sqrt_pos.mpr hp).ne'
    change deriv M (y t)*(κ/R^3)= -(2*b*t)/(μ+b*t^2)^2 at val
    rw [←sq] at val
    field_simp [k,nz] at val ⊢
    apply mul_right_cancel₀ (b:=R^3) (pow_ne_zero _ nz)
    linear_combination val
  filter_upwards [vol,near,good,one.eventually_nhds] with t dy mt hp eq
  refine ⟨eq.self_of_nhds,?_⟩
  have dm : DifferentiableAt ℝ (deriv M) (y t) :=
    ((mt.fderiv_right (m:=1) (by decide)).clm_apply (contDiffAt_const (c:=(1:ℝ)))).differentiableAt le_rfl
  have h:=(dm.hasDerivAt.comp t dy).unique (((signed_norm_quotient_rate μ b t hp).const_mul (-2*b/κ)).congr_of_eventuallyEq eq)
  field_simp [k,(Real.sqrt_pos.mpr hp).ne'] at h ⊢
  apply mul_right_cancel₀ (b:=(Real.sqrt (μ+b*t^2))^3) (pow_ne_zero _ (Real.sqrt_pos.mpr hp).ne')
  linear_combination h

end
end Ericksen.Variable
