import Ericksen.LiftedBallMass

namespace Ericksen.Plane.RadialLift
open Set Filter Topology MeasureTheory Local Phase
open scoped ContDiff Pointwise
noncomputable section

private theorem radius_sq (x : X) : (radius x)^2 = ∑ i, x i^2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem radial_sq_smul (L : ℝ) (x : X) :
    (radius (L • x))^2 = L^2 * (radius x)^2 := by
  simp only [radius_sq,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]

private theorem ball_dilation {L : ℝ} (hL : 0 < L) : fiveBall L = L • fiveBall 1 := by
  ext p
  constructor
  · intro hp
    refine ⟨L⁻¹ • p,?_,smul_inv_smul₀ hL.ne' p⟩
    change (radius (L⁻¹ • p.1))^2 + (L⁻¹*p.2)^2 < 1^2
    change (radius p.1)^2 + p.2^2 < L^2 at hp
    rw [radial_sq_smul,mul_pow,←mul_add,inv_pow,inv_mul_eq_div,div_lt_iff₀ (sq_pos_of_pos hL)]
    simpa using hp
  · rintro ⟨q,hq,rfl⟩
    change (radius q.1)^2 + q.2^2 < 1^2 at hq
    change (radius (L • q.1))^2 + (L*q.2)^2 < L^2
    rw [radial_sq_smul,mul_pow,←mul_add]
    simpa using mul_lt_mul_of_pos_left hq (sq_pos_of_pos hL)

/-- Actual product Lebesgue volume of the Euclidean five-ball scales as L⁵. -/
theorem fiveBall_volume {L : ℝ} (hL : 0 < L) :
    volume.real (fiveBall L) = volume.real (fiveBall 1)*L^5 := by
  letI : (volume : Measure Space).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
  have dim : Module.finrank ℝ Space = 5 := by simp [Space,X,Module.finrank_prod]
  rw [measureReal_def,ball_dilation hL,Measure.addHaar_smul_of_nonneg volume hL.le,dim,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hL.le _),mul_comm]
  rfl

theorem fiveBall_unit_volume_pos : 0 < volume.real (fiveBall 1) := by
  have op : IsOpen (fiveBall 1) := by unfold fiveBall radius; apply isOpen_lt <;> fun_prop
  have nonempty : (fiveBall 1).Nonempty := ⟨0, by norm_num [fiveBall,radius]⟩
  let K := Metric.closedBall (0:X) 1 ×ˢ Icc (-1:ℝ) 1
  have hk : IsCompact K := (isCompact_closedBall ..).prod isCompact_Icc
  have sub : fiveBall 1 ⊆ K := by
    intro p hp
    change (radius p.1)^2 + p.2^2 < 1^2 at hp
    apply And.intro
    · apply Metric.mem_closedBall.mpr
      rw [dist_zero_right]
      apply (norm_le_radius _).trans
      nlinarith [sq_nonneg p.2]
    · constructor <;> nlinarith [sq_nonneg (radius p.1)]
  exact ENNReal.toReal_pos (op.measure_pos volume nonempty).ne'
    ((measure_mono sub).trans_lt hk.measure_lt_top).ne

/-- Uniform bound for the centered mean square, divided by the actual
five-ball volume. The two geometric constants have different dimensions. -/
theorem centered_ball_average {ψ : P → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hψ : ContDiffOn ℝ 2 ψ {y | 0 < y 0}) (grad : halfPlaneGradientBound ψ C)
    {L : ℝ} (hL : 0 < L) :
    (∫ p in fiveBall L, (scalarLift ψ p - ψ ![L,0])^2) / volume.real (fiveBall L) ≤
      radialFactor*C^2 / volume.real (fiveBall 1) := by
  rw [fiveBall_volume hL,div_le_div_iff₀ (mul_pos fiveBall_unit_volume_pos (pow_pos hL _)) fiveBall_unit_volume_pos]
  have le := (centered_ball_mass hC hψ grad hL).2
  nlinarith only [mul_le_mul_of_nonneg_right le fiveBall_unit_volume_pos.le]

end
end Ericksen.Plane.RadialLift
