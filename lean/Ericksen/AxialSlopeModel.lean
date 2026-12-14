import Ericksen.OutwardRotationReduction

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology

/-- The normalized two-coordinate analytic model x=1/r, y=j/r². It tests the
role of axial-limit isolation separately from mechanical realizability. -/
def slopeModel (j r : ℝ) : ℝ×ℝ := (r⁻¹,j*(r^2)⁻¹)

def slopeModelAxial (x : ℝ×ℝ) : ℝ×ℝ := (0,x.1)

theorem slopeModel_radial (j : ℝ) {r : ℝ} (pos : 0<r) :
    HasDerivAt (slopeModel j) (r⁻¹ • (-(slopeModel j r).1,(-2:ℝ) • (slopeModel j r).2)) r := by
  have h := stableExteriorRay_deriv (0 : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) 1 j pos
  have he : stableExteriorRay (0 : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) 1 j=slopeModel j := by
    funext t; simp [slopeModel,stableExteriorRay,smul_eq_mul,mul_comm]
  simpa [he,slopeModel,smul_eq_mul,mul_comm] using h

theorem slopeModel_axial (j r : ℝ) :
    HasDerivAt (fun t => slopeModel t r) (r⁻¹ • slopeModelAxial (slopeModel j r)) j := by
  have h := (hasDerivAt_const j r⁻¹).prodMk ((hasDerivAt_id j).mul_const (r^2)⁻¹)
  simpa [slopeModel,slopeModelAxial,inv_pow,pow_two] using h

theorem slopeModel_far_limit (t : ℝ) :
    Tendsto (fun r => slopeModel (r^2*t) r) atTop (𝓝 (0,t)) := by
  apply (tendsto_inv_atTop_zero.prodMk_nhds (tendsto_const_nhds (x:=t))).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  ext <;> simp [slopeModel,hr.ne',mul_assoc,mul_comm,mul_left_comm]

theorem slopeModel_not_isolated : ¬isolatedAxialLimits slopeModel slopeModelAxial 0 := by
  intro iso
  let v : ℝ×ℝ := (0,1)
  have v0 := drift_zero_of_isolated_limits (H:=id) continuousAt_id rfl univ_mem
    (show InjOn id univ from Function.injective_id.injOn) iso v (δ:=1) zero_lt_one (by
      intro t _
      have lim : Tendsto (fun r => slopeModel (0+r^2*t) r) atTop (𝓝 (t • v)) := by
        simpa [v] using slopeModel_far_limit t
      exact ⟨drift_moving_limit lim,by simp [v,slopeModelAxial]⟩)
  have := congrArg Prod.snd v0
  norm_num [v] at this
end
end Ericksen.Plane.CylinderModes
