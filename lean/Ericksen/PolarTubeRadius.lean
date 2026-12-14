import Ericksen.UnitShellProjectorRates

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- At either pole and bounded logarithmic radius the spherical distance is at most
(π/2) exp(T) times the physical transverse radius. The comparison is uniform in longitude. -/
theorem tube_angle_le_radius (e θ t T : ℝ) (pole : e=0 ∨ e=Real.pi)
    (lat : θ∈Ioo 0 Real.pi) (small : |θ-e|≤1) (time : |t|≤T) :
    |θ-e|≤(Real.pi/2*Real.exp T)*(Real.exp t*Real.sin θ) := by
  have sinEq : Real.sin |θ-e|=Real.sin θ:=by
    rcases pole with rfl|rfl
    · rw [sub_zero,abs_of_pos lat.1]
    · rw [abs_of_neg (sub_neg.mpr lat.2),neg_sub,Real.sin_pi_sub]
  have ch:=Real.mul_le_sin (abs_nonneg (θ-e)) (small.trans (by linarith [Real.pi_gt_three] : (1:ℝ)≤Real.pi/2))
  rw [sinEq] at ch
  have prod : 1≤Real.exp T*Real.exp t:=by rw [←Real.exp_add,←Real.exp_zero];exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp time).1])
  have h:=(le_div_iff₀ (by positivity : 0<2/Real.pi)).mpr (by simpa only [mul_comm] using ch : |θ-e| *(2/Real.pi)≤Real.sin θ)
  calc
    _ ≤ Real.sin θ/(2/Real.pi):=h
    _ = Real.pi/2*Real.sin θ:=by field_simp;ring
    _ ≤ Real.pi/2*Real.sin θ*(Real.exp T*Real.exp t):=le_mul_of_one_le_right (mul_nonneg (by positivity) (Real.sin_pos_of_pos_of_lt_pi lat.1 lat.2).le) prod
    _ = _:=by ring

/-- A bound on all transverse director readings yields the two different stress powers,
including mixed readings between different transverse directions. -/
theorem tube_rank_one_powers (a n : V) (unit : dot a a=1) (axis : dot n n=1)
    {L u α : ℝ} (pL : 0<L) (pu : 0<u)
    (small : ∀ w : V,dot n w=0 → ‖w‖≤1 → |dot a w|≤L*u^α) :
    ∀ v w : V,dot n v=0 → dot n w=0 → ‖v‖≤1 → ‖w‖≤1 →
      |dot v ((vecMulVec a a).mulVec w)|≤max (L*L) (3*L)*u^(2*α) ∧
      |dot n ((vecMulVec a a).mulVec w)|≤max (L*L) (3*L)*u^α := by
  intro v w hv hw pv pw
  have sa : ‖a‖≤1:=norm_le_of_squareSum_one (by simpa [squareSum,pow_two,dot] using unit)
  have sn : ‖n‖≤1:=norm_le_of_squareSum_one (by simpa [squareSum,pow_two,dot] using axis)
  have an : |dot a n|≤3:=(material_abs_dot_bound a n).trans (by nlinarith [mul_le_mul sa sn (norm_nonneg _) zero_le_one])
  have p : 0≤u^α:=Real.rpow_nonneg pu.le _
  rw [rank_one_component,rank_one_component,abs_mul,abs_mul,two_mul,Real.rpow_add pu]
  constructor
  · calc
      _ ≤ L*u^α*(L*u^α):=mul_le_mul (small v hv pv) (small w hw pw) (abs_nonneg _) (mul_nonneg pL.le p)
      _ = (L*L)*(u^α*u^α):=by ring
      _ ≤ _:=mul_le_mul_of_nonneg_right (le_max_left ..) (mul_nonneg p p)
  · exact (mul_le_mul an (small w hw pw) (abs_nonneg _) (by norm_num)).trans
      (by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right (le_max_right ..) p)

end
end Ericksen.Plane.Dilation
