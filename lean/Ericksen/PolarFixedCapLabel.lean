import Ericksen.PolarCapSpectralBounds

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped ContDiff

/-- Spectral isolation on a whole lifted cap. The ratio stays in one
interval, while every other principal velocity component costs one radius. -/
structure PoleIsolatedLabel {d c q U spinRate S} (g : DevelopedPolarFamily d c q U spinRate S) (e : ℝ)
    (i : Fin 3) (s δ B : ℝ) : Prop where
  width : 0<s
  small : s≤1/2
  gap : 0<δ
  bound : 0≤B
  labels : ∀ z : poleSide e,poleSideRadius z≤s →
    |poleShellRatio g z.val-d i|<δ ∧ ∀ j,j≠i → δ≤|d j-poleShellRatio g z.val|
  readings : ∀ z : poleSide e,poleSideRadius z≤s → ∀ j,j≠i →
    let f:=g.frame (poleUnitLabel z.val)
    |dot (poleShellSpeeds g z.val).1 (materialColumns f f.point j)|≤B*poleSideRadius z

/-- A continuous, measured squared-speed quotient selects one label
before the varying mark on the entire unwrapped cap. No eigenvector sign
and no return map after a turn is assumed. -/
theorem pole_fixed_cap_label {d c q U spinRate S} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (g : DevelopedPolarFamily d c q U spinRate S) (H : PoleMatchedDevelopment g)
    {e : ℝ} (pole : e=0 ∨ e=Real.pi) (E : PoleVerifiedPhaseBounds g e) :
    ∃ i s δ B,PoleIsolatedLabel g e i s δ B := by
  obtain ⟨K,pK,res⟩:=pole_cap_spectral_residuals pos inj g H E
  obtain ⟨δ,pδ,sep⟩:=spectrum_isolation_radius d inj
  let t:=min (1/4:ℝ) (δ/(12*(K+1)))
  have pd : 0<12*(K+1):=by positivity
  have pt : 0<t:=lt_min (by norm_num) (div_pos pδ pd)
  let T:={z : shellStrip | |z.val.1-e|≤t}
  have coord (z) (hz : z∈T):=pole_short_cap_coordinates pole z (hz.trans (min_le_left ..))
  have small (z) (hz : z∈T) : Real.sin z.val.1≤1/2:=(coord z hz).2.trans (hz.trans ((min_le_left ..).trans (by norm_num : (1/4:ℝ)≤1/2)))
  have cover (z) (hz : z∈T) : ∃ j,|poleShellRatio g z-d j|<δ:=by
    let f:=g.frame (poleUnitLabel z)
    let v:=(poleShellSpeeds g z).1
    obtain ⟨j,large⟩:=pole_velocity_large_reading (marked_director_grams f pos inj).1 v
    have h:=res ⟨z,(coord z hz).1⟩ (small z hz) j
    have height:=pole_half_cap_height z (small z hz)
    rw [show v 2=Real.cos z.val.1 from (pole_shell_velocity_components g H z).1] at large
    let b:=|dot v (materialColumns f f.point j)|
    have floor : 1/6≤b:=by change 1/6≤|dotProduct v (materialColumns f f.point j)|;linarith
    have narrow:= (le_div_iff₀ pd).mp (show t≤δ/(12*(K+1)) from min_le_right ..)
    have rad : Real.sin z.val.1≤t:=(coord z hz).2.trans hz
    change |d j-poleShellRatio g z| * b≤K*Real.sin z.val.1 at h
    refine ⟨j,?_⟩;rw [abs_sub_comm]
    nlinarith only [h,mul_le_mul_of_nonneg_left floor (abs_nonneg (d j-poleShellRatio g z)),mul_le_mul_of_nonneg_left rad pK,narrow,pt,mul_nonneg pK pt.le]
  have ct : ContinuousOn (poleShellRatio g) T:=fun z hz=>(pole_shell_ratio_continuousAt g H z
    (abs_pos.mp ((by norm_num : (0:ℝ)<1/2).trans_le (pole_half_cap_height _ (small z hz))))).continuousWithinAt
  obtain ⟨i,fixed⟩:=principal_label_of_connected_reading (polar_tube_connected pole pt) _ ct d sep cover
  let s:=min (1/2:ℝ) (t/(Real.pi/2))
  have cap (z : poleSide e) (hz : poleSideRadius z≤s) : z.val∈T:=
    (pole_side_angle_bound pole z).trans (by rw [mul_comm];exact (le_div_iff₀ (by positivity : 0<Real.pi/2)).mp (hz.trans (min_le_right ..)))
  have other (z : poleSide e) (hz : poleSideRadius z≤s) (j : Fin 3) (ne : j≠i) : δ≤|d j-poleShellRatio g z.val|:=by
    rw [abs_sub_comm];exact le_of_not_gt (fun h=>ne ((fixed _ (cap _ hz) j).mp h))
  refine ⟨i,s,δ,K/δ,⟨lt_min (by norm_num) (div_pos pt (by positivity)),min_le_left ..,pδ,div_nonneg pK pδ.le,
    fun z hz=>⟨(fixed _ (cap _ hz) i).mpr rfl,other z hz⟩,?_⟩⟩
  intro z hz j ne f
  have bd:=res z (hz.trans (min_le_left ..)) j
  have ineq:=(mul_le_mul_of_nonneg_right (other z hz j ne) (abs_nonneg _)).trans bd
  rw [div_mul_eq_mul_div];apply (le_div_iff₀ pδ).mpr
  simpa only [mul_comm δ] using ineq

end
end Ericksen.Plane.Dilation
