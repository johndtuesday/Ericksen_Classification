import Ericksen.WeightedPhaseGrowth
import Mathlib.MeasureTheory.Integral.Prod

namespace Ericksen.Plane
open Set MeasureTheory Local Phase
noncomputable section

/-- After multiplication by the four-dimensional radial Jacobian, the square
of the phase oscillation is dominated by a linear function of the radius. -/
theorem weighted_phase_square_le {ψ : P → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hψ : DifferentiableOn ℝ ψ {y | 0 < y 0}) (grad : halfPlaneGradientBound ψ C)
    {r L z : ℝ} (hr : 0 < r) (hrL : r ≤ L) (hz : |z| ≤ L) :
    r^3 * (ψ ![r,z] - ψ ![L,0])^2 ≤ (C*L)^2 * r := by
  have logle := Real.log_le_sub_one_of_pos (div_pos (hr.trans_le hrL) hr)
  have le := (phase_log_growth hC hψ grad hr hrL hz).trans
    (mul_le_mul_of_nonneg_left (show 1 + Real.log (L/r) ≤ L/r by linarith) hC)
  rw [← mul_div_assoc] at le
  have sq := (sq_le_sq₀ (abs_nonneg _) (div_nonneg (mul_nonneg hC (hr.trans_le hrL).le) hr.le)).mpr le
  rw [sq_abs, div_pow] at sq
  have h := (le_div_iff₀ (sq_pos_of_pos hr)).mp sq
  calc
    _ = ((ψ ![r,z] - ψ ![L,0])^2 * r^2) * r := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h hr.le

/-- The actual phase has finite quadratic mass on the radius-height cylinder,
including radii approaching zero. Dividing the bound by L^5 gives C^2 for
every L>0. The measure is dr dz and the integrand includes the r^3 Jacobian. -/
theorem weighted_phase_cylinder_mass {ψ : P → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hψ : DifferentiableOn ℝ ψ {y | 0 < y 0}) (grad : halfPlaneGradientBound ψ C)
    {L : ℝ} (hL : 0 < L) :
    let D := Ioc (0:ℝ) L ×ˢ Ioc (-L) L
    let f := fun p : ℝ × ℝ => p.1^3 * (ψ ![p.1,p.2] - ψ ![L,0])^2
    IntegrableOn f D (volume.prod volume) ∧
      (∫ p in D, f p ∂volume.prod volume) ≤ C^2 * L^5 := by
  intro D f
  let K := (C*L)^2
  let g := fun p : ℝ × ℝ => K*p.1
  have meas : MeasurableSet D := measurableSet_Ioc.prod measurableSet_Ioc
  have ia : IntegrableOn (fun r : ℝ => K*r) (Ioc 0 L) := by
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).mp
      ((continuous_const.mul continuous_id).intervalIntegrable ..)
  have ib : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc (-L) L) := by
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : -L ≤ L)).mp
      (continuous_const.intervalIntegrable ..)
  have ig : IntegrableOn g D (volume.prod volume) := by
    simpa [D,g,IntegrableOn,Measure.prod_restrict] using ia.mul_prod ib
  have path : Continuous (fun p : ℝ × ℝ => (![p.1,p.2] : P)) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  have phase : ContinuousOn (fun p : ℝ × ℝ => ψ ![p.1,p.2]) D :=
    hψ.continuousOn.comp path.continuousOn (fun _ hp => hp.1.1)
  have cf : ContinuousOn f D :=
    (continuous_fst.continuousOn.pow 3).mul ((phase.sub continuousOn_const).pow 2)
  have bound : ∀ p ∈ D, f p ≤ g p := fun p hp =>
    weighted_phase_square_le hC hψ grad hp.1.1 hp.1.2 (abs_le.mpr ⟨hp.2.1.le,hp.2.2⟩)
  have int : IntegrableOn f D (volume.prod volume) := by
    apply ig.mono' (cf.aestronglyMeasurable meas)
    filter_upwards [ae_restrict_mem meas] with p hp
    have nn : 0 ≤ f p := mul_nonneg (pow_nonneg hp.1.1.le _) (sq_nonneg _)
    simpa [Real.norm_eq_abs,abs_of_nonneg nn] using bound p hp
  refine ⟨int,(setIntegral_mono_on int ig meas bound).trans_eq ?_⟩
  have major := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun r : ℝ => K*r) (fun _ : ℝ => (1:ℝ)) (Ioc 0 L) (Ioc (-L) L)
  simp only [mul_one] at major
  change (∫ p in Ioc (0:ℝ) L ×ˢ Ioc (-L) L, K*p.1 ∂volume.prod volume) = _
  rw [major, ← intervalIntegral.integral_of_le hL.le,
    ← intervalIntegral.integral_of_le (by linarith : -L ≤ L),
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
  simp [K]
  ring

end
end Ericksen.Plane
