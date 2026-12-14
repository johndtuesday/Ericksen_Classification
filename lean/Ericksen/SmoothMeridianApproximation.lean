import Ericksen.QuotientWorkIntegrals
import Mathlib.Analysis.Calculus.BumpFunction.Convolution

namespace Ericksen.Variable
open Set Filter Topology MeasureTheory Matrix Ericksen.Local Ericksen.Phase Ericksen.Plane Ericksen.Plane.RadialLift
open scoped ContDiff ENNReal NNReal
noncomputable section

open scoped Convolution Pointwise
open ContinuousLinearMap

/-- Mollification approximates a compact C¹ test by smooth tests supported
in one compact set, at fixed positive distance from the axis. The Cartesian
derivatives converge everywhere and have a common global norm bound. -/
theorem smooth_meridian_tests {t : P→ℝ} (ct : ContDiff ℝ 1 t) (hc : HasCompactSupport t)
    {ε : ℝ} (ep : 0<ε) (zero : ∀ y : P,y 0≤ε → t y=0) :
    ∃ (s : ℕ→P→ℝ) (K : Set P) (D : ℝ), IsCompact K ∧ 0≤D ∧
      (∀ n,ContDiff ℝ ∞ (s n) ∧ tsupport (s n)⊆K ∧ (∀ y : P,y 0≤ε/2 → s n y=0) ∧
        ∀ y,‖fderiv ℝ (s n) y‖≤D) ∧
      ∀ y,Tendsto (fun n=>fderiv ℝ (s n) y) atTop (𝓝 (fderiv ℝ t y)) := by
  classical
  let d := fderiv ℝ t
  have cd : Continuous d := ct.continuous_fderiv le_rfl
  have kd : HasCompactSupport d := hc.fderiv ℝ
  obtain ⟨M,hM⟩ := kd.exists_bound_of_continuousOn cd.continuousOn
  have globalD (y : P) : ‖d y‖≤max M 0 := by
    by_cases mem : y∈tsupport d
    · exact (hM y mem).trans (le_max_left ..)
    · simp [image_eq_zero_of_nmem_tsupport mem]
  obtain ⟨δ,dp,ud⟩ := Metric.uniformContinuous_iff.mp (kd.uniformContinuous_of_continuous cd) 1 one_pos
  let b := min (ε/2) δ
  have bp : 0<b := lt_min (half_pos ep) dp
  let rad (n : ℕ) := b*(1/((n:ℝ)+1))
  have rp (n : ℕ) : 0<rad n := by dsimp [rad]; positivity
  have rb (n : ℕ) : rad n≤b := by
    apply (mul_le_of_le_one_right bp.le _)
    exact (div_le_iff₀ (by positivity)).2 (by simp)
  let φ (n : ℕ) : ContDiffBump (0:P) := ⟨rad n/2,rad n,half_pos (rp n),half_lt_self (rp n)⟩
  let k (n : ℕ) := (φ n).normed volume
  let s (n : ℕ) := k n ⋆[lsmul ℝ ℝ,volume] t
  let K := Metric.closedBall (0:P) b + tsupport t
  have kc : IsCompact K := (isCompact_closedBall _ _).add hc
  have ds (n : ℕ) (y : P) : fderiv ℝ (s n) y = (k n ⋆[lsmul ℝ ℝ,volume] d) y := by
    rw [(hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) (φ n).continuous_normed.locallyIntegrable ct y).fderiv]
    rfl
  have ks (n : ℕ) : Function.support (k n)⊆Metric.ball (0:P) (rad n) := (φ n).support_normed_eq.subset
  refine ⟨s,K,max M 0+1,kc,by positivity,fun n=>⟨?_,?_,?_,?_⟩,?_⟩
  · exact (φ n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ) (φ n).contDiff_normed ct.continuous.locallyIntegrable
  · apply closure_minimal _ kc.isClosed
    exact (support_convolution_subset (lsmul ℝ ℝ)).trans <| add_subset_add
      ((ks n).trans (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (rb n)))) subset_closure
  · intro y hy
    by_contra h
    obtain ⟨u,hu,v,hv,uv⟩ := support_convolution_subset (lsmul ℝ ℝ) (show y∈Function.support (s n) from h)
    have bu : ‖u‖<rad n := by simpa [Metric.mem_ball,dist_zero_right] using ks n hu
    have low := (neg_le_abs (u 0)).trans (norm_le_pi_norm u 0)
    have le := (rb n).trans (min_le_left (ε/2) δ)
    have add := congrFun uv (0:Fin 2)
    change u 0+v 0=y 0 at add
    exact hv (zero v (by linarith))
  · intro y
    have close := (φ n).dist_normed_convolution_le (μ:=volume) (g:=d) (x₀:=y) cd.aestronglyMeasurable
      (fun x hx=>(ud (lt_of_lt_of_le (Metric.mem_ball.mp hx) ((rb n).trans (min_le_right ..)))).le)
    rw [ds]
    exact (norm_le_norm_add_norm_sub' _ _).trans (by linarith [globalD y,show ‖(k n ⋆[lsmul ℝ ℝ,volume] d) y-d y‖≤1 from close])
  · intro y
    simp_rw [ds]
    apply ContDiffBump.convolution_tendsto_right_of_continuous _ cd
    simpa [φ,rad] using (tendsto_const_nhds (x:=b)).mul tendsto_one_div_add_atTop_nhds_zero_nat

end
end Ericksen.Variable

