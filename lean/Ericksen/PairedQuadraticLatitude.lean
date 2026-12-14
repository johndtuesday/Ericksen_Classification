import Ericksen.PairedQuadraticReadings

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- The spherical pressure operator evaluated from the first two actual
derivatives of the measured scalar profile. -/
theorem spherical_pressure_expanded {M : ℝ→ℝ} {v : ℝ} (sm : ContDiffAt ℝ 2 M v) :
    angularNormOperator M v=6*M v-2*v*deriv M v+(1-v^2)*deriv (deriv M) v := by
  have dm : DifferentiableAt ℝ (deriv M) v :=
    ((sm.fderiv_right (m:=1) (by decide)).clm_apply (contDiffAt_const (c:=(1:ℝ)))).differentiableAt le_rfl
  rw [angularNormOperator,(((hasDerivAt_const v 1).sub (hasDerivAt_pow 2 v)).mul dm.hasDerivAt).deriv]
  ring

/-- The last implication of Lemma I.1 for a nonconstant even quadratic
forward norm. The reciprocal pressure equation forces mu nonzero and
fixes the additive latitude constant, for either sign of angular rate.
Only local scalar data at the measured latitude are used. -/
theorem paired_quadratic_latitude {M y : ℝ→ℝ} {μ b κ x B : ℝ} (k : κ≠0) (nb : b≠0)
    (pos : 0<μ+b*x^2) (sm : ContDiffAt ℝ 2 M (y x))
    (vol : ∀ᶠ t in 𝓝 x,HasDerivAt y (κ/(Real.sqrt (μ+b*t^2))^3) t)
    (recip : (fun t=>M (y t)) =ᶠ[𝓝 x] fun t=>(μ+b*t^2)⁻¹)
    (invEq : angularNormOperator M =ᶠ[𝓝 (y x)] fun _=>B) :
    μ≠0 ∧ y =ᶠ[𝓝 x] fun t=>κ*t/(μ*Real.sqrt (μ+b*t^2)) := by
  let c:= -2*b*μ/κ^2
  have jets:=paired_quadratic_readings k pos sm vol recip
  have lim:=vol.self_of_nhds.continuousAt.tendsto
  have reg:=lim.eventually (sm.eventually (by decide))
  have good : ∀ᶠ t in 𝓝 x,0<μ+b*t^2 := (show ContinuousAt (fun t : ℝ=>μ+b*t^2) x by fun_prop).eventually (Ioi_mem_nhds pos)
  have law : (fun t=>6*M (y t)-2*y t*deriv M (y t)+(1-(y t)^2)*c) =ᶠ[𝓝 x] fun _=>B := by
    filter_upwards [jets,reg,lim.eventually invEq] with t h m eq
    rwa [spherical_pressure_expanded m,h.2] at eq
  have measured : ∀ᶠ t in 𝓝 x,κ*t=μ*y t*Real.sqrt (μ+b*t^2) := by
    filter_upwards [reg,vol,good,jets,law.eventually_nhds] with t m dy hp j eq
    let d:=κ/(Real.sqrt (μ+b*t^2))^3
    have nz : d≠0 := div_ne_zero k (pow_ne_zero _ (Real.sqrt_pos.mpr hp).ne')
    have m' := m.differentiableAt (by decide)
    have md : DifferentiableAt ℝ (deriv M) (y t) :=
      ((m.fderiv_right (m:=1) (by decide)).clm_apply (contDiffAt_const (c:=(1:ℝ)))).differentiableAt le_rfl
    have z:=(((m'.hasDerivAt.comp t dy).const_mul 6).sub
      ((dy.const_mul 2).mul (md.hasDerivAt.comp t dy)) |>.add
      (((hasDerivAt_const t 1).sub (dy.pow 2)).mul_const c)).unique ((hasDerivAt_const t B).congr_of_eventuallyEq eq)
    change 6*(deriv M (y t)*d)-(2*d*deriv M (y t)+(2*y t)*(deriv (deriv M) (y t)*d))+
      (0-(2:ℕ)*(y t)^(2-1)*d)*c=0 at z
    rw [j.2] at z
    have mid : deriv M (y t)=y t*c := by
      apply sub_eq_zero.mp
      apply mul_right_cancel₀ (b:=d) nz
      linear_combination z/4
    rw [j.1] at mid;dsimp only [c] at mid
    field_simp [k,(Real.sqrt_pos.mpr hp).ne'] at mid
    apply mul_left_cancel₀ (a:=b*κ) (mul_ne_zero nb k)
    linear_combination mid/2
  have nμ : μ≠0 := by
    intro zero
    have flat : (fun t : ℝ=>t) =ᶠ[𝓝 x] fun _=>0 := measured.mono fun t h=>by
      simpa [zero,k] using h
    have h:=(hasDerivAt_id x).unique ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq flat)
    norm_num at h
  refine ⟨nμ,?_⟩
  filter_upwards [good,measured] with t hp h
  apply (eq_div_iff (mul_ne_zero nμ (Real.sqrt_pos.mpr hp).ne')).mpr
  linarith only [h,mul_left_comm (y t) μ (Real.sqrt (μ+b*t^2))]

/-- The constant positive norm branch of I.1. The signed volume
equation integrates on one neighborhood, preserving the free intercept. -/
theorem paired_constant_latitude {y : ℝ→ℝ} {μ κ x : ℝ}
    (vol : ∀ᶠ t in 𝓝 x,HasDerivAt y (κ/(Real.sqrt μ)^3) t) :
    ∃ c : ℝ,y =ᶠ[𝓝 x] fun t=>κ/(Real.sqrt μ)^3*t+c := by
  let a:=κ/(Real.sqrt μ)^3
  obtain ⟨r,pr,sub⟩:=Metric.mem_nhds_iff.mp vol
  obtain ⟨c,h⟩:=Metric.isOpen_ball.exists_eq_add_of_deriv_eq (convex_ball x r).isPreconnected
    (f:=y) (g:=fun t=>a*t) (fun t ht=>(sub ht).differentiableAt.differentiableWithinAt)
    (fun t _=>((hasDerivAt_id t).const_mul a).differentiableAt.differentiableWithinAt)
    (fun t ht=>by rw [(sub ht).deriv];simpa [a] using (((hasDerivAt_id t).const_mul a).deriv.symm))
  exact ⟨c,Filter.mem_of_superset (Metric.ball_mem_nhds x pr) h⟩

end
end Ericksen.Variable
