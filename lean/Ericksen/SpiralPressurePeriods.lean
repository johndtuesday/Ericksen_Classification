import Ericksen.SpiralCylinderForce

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix MeasureTheory

/-- Forward trace-force circulation on an arbitrary lifted angular interval, at any
fixed positive radius and height. Reversed endpoints reverse the circulation. -/
theorem spiral_interval_work (a b s d r z u v : ℝ) (hr : 0<r) :
    (∫ t in u..v,let x:=cyl r t z
      dot (divergence (pullMetric (spiralCylinder a b s d)) x) (![-x 1,x 0,0]))=
      (v-u)*(2*a^2*s) := by
  have eq (t : ℝ):=spiral_cylinder_angular_work a b s d (cyl r t z)
    (show 0<radiusSq (cyl r t z) from (BlockStress.radius_cyl ..) ▸ sq_pos_of_pos hr)
  simp only [eq,intervalIntegral.integral_const,smul_eq_mul]

/-- The two physical one-turn periods for the logarithmic cylinder and its explicit reciprocal.
No volume relation is needed for these work formulas. -/
theorem spiral_trace_periods (a b s r z : ℝ) (hr : 0<r) :
    let F:=spiralCylinder a b s 0
    let G:=spiralCylinder a⁻¹ b⁻¹ (-s) (s*Real.log a)
    let W:=fun H t=>let x:=cyl r t z;dot (divergence (pullMetric H) x) (![-x 1,x 0,0])
    (∫ t in (0:ℝ)..(2*Real.pi),W F t)=4*Real.pi*a^2*s ∧
    (∫ t in (0:ℝ)..(2*Real.pi),W G t)= -4*Real.pi*(a⁻¹)^2*s := by
  intro F G W
  constructor
  · exact (spiral_interval_work a b s 0 r z 0 _ hr).trans (by ring)
  · exact (spiral_interval_work a⁻¹ b⁻¹ (-s) _ r z 0 _ hr).trans (by ring)

/-- Angular velocity on an actual physical circle. -/
theorem spiral_circle_velocity (r z t : ℝ) :
    let x:=cyl r t z
    HasDerivAt (fun v=>cyl r v z) (![-x 1,x 0,0] : V) t := by
  intro x
  apply hasDerivAt_pi.mpr;intro i;fin_cases i
  · simpa [x,cyl] using (Real.hasDerivAt_cos t).const_mul r
  · simpa [x,cyl] using (Real.hasDerivAt_sin t).const_mul r
  · exact hasDerivAt_const t z

/-- Any pressure on the angular cover reading this force has its full affine
increment on every interval. A single turn changes it by 4πa²s. -/
theorem spiral_lifted_pressure_increment (a b s d r z : ℝ) (hr : 0<r) (P : ℝ→ℝ)
    (bal : ∀ t,let x:=cyl r t z
      HasDerivAt P (dot (divergence (pullMetric (spiralCylinder a b s d)) x) (![-x 1,x 0,0])) t)
    (u v : ℝ) : P v-P u=(v-u)*(2*a^2*s) := by
  have der (t : ℝ) : HasDerivAt P (2*a^2*s) t:=by
    have h:=bal t
    rw [←spiral_cylinder_angular_work a b s d (cyl r t z) (by rw [BlockStress.radius_cyl];positivity)]
    exact h
  have eq:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t (_ : t∈uIcc u v)=>der t) intervalIntegrable_const
  simpa only [intervalIntegral.integral_const,smul_eq_mul] using eq.symm

/-- Local pressure germs cannot be represented by one real Cartesian potential around
a complete positive-radius circle when both the planar scale and the shear are nonzero. -/
theorem spiral_no_circle_pressure (a b s d r z : ℝ) (ha : a≠0) (hs : s≠0) (hr : 0<r) :
    ¬∃ P : V→ℝ,∀ t,pressureBalances (pullMetric (spiralCylinder a b s d)) P (cyl r t z) := by
  rintro ⟨P,bal⟩
  have h:=spiral_lifted_pressure_increment a b s d r z hr (fun t=>P (cyl r t z)) (by
    intro t;obtain ⟨dp,read⟩:=(pressure_reads_force (bal t)).self_of_nhds
    exact (dp.hasFDerivAt.comp_hasDerivAt t (spiral_circle_velocity r z t)).congr_deriv (read _))
    0 (2*Real.pi)
  have ret : cyl r (2*Real.pi) z=cyl r 0 z:=by simp [cyl]
  simp only [ret,sub_self,sub_zero] at h
  exact (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
    (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ha)) hs)) h.symm

end
end Ericksen.Plane.Dilation
