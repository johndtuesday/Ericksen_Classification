import Ericksen.UniformRecenteredSeries

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

open scoped NNReal ENNReal

/-- A real analytic Cartesian germ has uniform factorial derivative
bounds on an entire smaller ball. The same two constants work for all
centers in the ball and all derivative orders, including zero. -/
theorem factorial_of_analytic_germ {F : V→V} {x : V} (an : AnalyticAt ℝ F x) :
    ∃ r C A : ℝ,0<r ∧ 0≤C ∧ 0<A ∧ ContDiffOn ℝ ∞ F (Metric.ball x r) ∧
      ∀ z∈Metric.ball x r,∀ n : ℕ,‖iteratedFDeriv ℝ n F z‖≤C*(n.factorial:ℝ)*A^n := by
  obtain ⟨p,R,h⟩:=an
  obtain ⟨s,ps,sR⟩:=ENNReal.lt_iff_exists_nnreal_btwn.mp h.r_pos
  let r : ℝ≥0:=s/2
  have ps' : 0<s := ENNReal.coe_pos.mp ps
  have pr : 0<r := half_pos ps'
  have sum : r+r=s := add_halves s
  have sub : (r:ℝ≥0∞)<R :=
    (ENNReal.coe_le_coe.mpr (half_le_self (zero_le s))).trans_lt sR
  have small : (r:ℝ≥0∞)+r<p.radius := by rw [←ENNReal.coe_add,sum];exact sR.trans_le h.r_le
  obtain ⟨C,major⟩:=uniform_recentered_coefficients p r small
  have near {z : V} (hz : z∈Metric.ball x (r:ℝ)) : ‖z-x‖₊<r := by
    exact_mod_cast (show ‖z-x‖<(r:ℝ) by simpa [Metric.mem_ball,dist_eq_norm] using hz)
  have recenter {z : V} (hz : z∈Metric.ball x (r:ℝ)) :
      HasFPowerSeriesOnBall F (p.changeOrigin (z-x)) z (R-‖z-x‖₊) := by
    simpa only [add_sub_cancel] using h.changeOrigin ((ENNReal.coe_lt_coe.mpr (near hz)).trans sub)
  have pr' : 0<(r:ℝ) := pr
  refine ⟨r,C,(r:ℝ)⁻¹,pr',C.coe_nonneg,inv_pos.mpr pr',fun z hz=>
    (recenter hz).analyticAt.contDiffAt.contDiffWithinAt,?_⟩
  intro z hz n
  have bound : ‖p.changeOrigin (z-x) n‖*(r:ℝ)^n≤(C:ℝ) := by
    exact_mod_cast major (z-x) (near hz).le n
  have b : ‖p.changeOrigin (z-x) n‖≤(C:ℝ)*(r:ℝ)⁻¹^n := by
    rw [inv_pow,←div_eq_mul_inv];exact (le_div_iff₀ (pow_pos pr' _)).mpr bound
  exact (derivative_norm_of_series (recenter hz) n).trans
    ((mul_le_mul_of_nonneg_left b (by positivity)).trans_eq (by ring))

/-- The archived interior factorial estimate is equivalent to analytic
regularity of the mixed equations. Both directions refer to the very
same C³ placement and C² pressure germs. -/
theorem mixed_factorial_iff_analytic : mixedFactorialInteriorEstimates ↔ mixedInteriorRegularity :=
  ⟨mixed_regularity_of_factorial,fun h F P x sf sp eq=>factorial_of_analytic_germ (h F P x sf sp eq)⟩

/-- The generic external properly elliptic interior principle discharges
the original factorial estimate, including a common radius and constants. -/
theorem mixed_factorial_of_constraint_interior (morrey : analyticConstraintInterior) :
    mixedFactorialInteriorEstimates := mixed_factorial_iff_analytic.mpr (mixed_of_analytic_constraint_interior morrey)

end
end Ericksen.Variable
