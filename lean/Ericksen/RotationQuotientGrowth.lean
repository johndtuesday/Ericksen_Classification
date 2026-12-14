import Ericksen.RotationQuotientPaths
import Ericksen.KillingPlaneArea
namespace Ericksen.OneTwist
open Set Filter Topology MeasureTheory
open scoped ENNReal
noncomputable section

/-- Physical area of the normalized pure-rotation metric in (r,z) coordinates,
restricted to the half-plane r>0. -/
def rotationPlaneArea (ω : ℝ) : Measure (ℝ × ℝ) :=
  volume.withDensity (fun p=>if 0<p.1 then ENNReal.ofReal (1/(ω^2*p.1^2)) else 0)

/-- An intrinsic ball of radius (2n+2)/|ω| has area at least exp(n)/(4ω²).
The witnesses travel only in positive radius. -/
theorem rotation_ball_exponential {ω n : ℝ} (ho : ω≠0) (hn : 1≤n) :
    ENNReal.ofReal (Real.exp n/(4*ω^2))≤rotationPlaneArea ω (rotationReachBall ω ((2*n+2)/|ω|)) := by
  let B:=Icc (1:ℝ) 2 ×ˢ Icc (0:ℝ) (Real.exp n)
  have mb : MeasurableSet B:=measurableSet_Icc.prod measurableSet_Icc
  have vol : volume B=ENNReal.ofReal (Real.exp n) := by
    dsimp only [B];rw [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc];norm_num
  apply le_trans _ (measure_mono (μ:=rotationPlaneArea ω) (rotation_box_reachable ho hn))
  change _≤rotationPlaneArea ω B
  rw [rotationPlaneArea,withDensity_apply _ mb]
  have h : (∫⁻ _ in B,ENNReal.ofReal (1/(4*ω^2)))≤
      ∫⁻ p in B,if 0<p.1 then ENNReal.ofReal (1/(ω^2*p.1^2)) else 0 := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem mb] with p hp
    have hr : 0<p.1:=zero_lt_one.trans_le hp.1.1
    rw [if_pos hr];apply ENNReal.ofReal_le_ofReal
    apply one_div_le_one_div_of_le (mul_pos (sq_pos_of_ne_zero ho) (sq_pos_of_pos hr))
    have sq:=pow_le_pow_left₀ hr.le hp.1.2 2
    nlinarith only [mul_le_mul_of_nonneg_left sq (sq_nonneg ω)]
  apply le_trans _ h
  simp only [lintegral_const,Measure.restrict_apply_univ,vol]
  rw [←ENNReal.ofReal_mul (by positivity)];apply ENNReal.ofReal_le_ofReal;ring_nf;exact le_rfl

/-- No uniform quadratic upper bound can hold for these rotation balls.
This uses actual path costs and planar integrals rather than a curvature theorem. -/
theorem rotation_area_not_quadratic {ω : ℝ} (ho : ω≠0) (C : ℝ) (hc : 0<C) :
    ∃ R>0,ENNReal.ofReal (C*R^2)<rotationPlaneArea ω (rotationReachBall ω R) := by
  have grow : Tendsto (fun x : ℝ=>Real.exp x/x^2) atTop atTop:=by
    simpa using (tendsto_exp_div_rpow_atTop (2:ℝ))
  obtain ⟨n,hn,gt⟩:=( (eventually_ge_atTop (1:ℝ)).and (grow.eventually_gt_atTop (64*C)) ).exists
  let R:=(2*n+2)/|ω|
  have np : 0<n:=by linarith
  have rp : 0<R:=div_pos (by linarith) (abs_pos.mpr ho)
  refine ⟨R,rp,lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_) (rotation_ball_exponential ho hn)⟩
  have up : (2*n+2)^2≤(4*n)^2:=pow_le_pow_left₀ (by linarith) (by linarith) 2
  have g:=(lt_div_iff₀ (sq_pos_of_pos np)).mp gt
  dsimp only [R];rw [div_pow,sq_abs,lt_div_iff₀ (by positivity)]
  rw [show C*((2*n+2)^2/ω^2)*(4*ω^2)=4*C*(2*n+2)^2 by field_simp [ho];ring]
  nlinarith only [mul_le_mul_of_nonneg_left up hc.le,g]
end
end Ericksen.OneTwist
