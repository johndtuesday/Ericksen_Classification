import Ericksen.PhysicalProperQuotients
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame Ericksen.Phase Ericksen.Plane Ericksen.Plane.CylinderModes Ericksen.Plane.Dilation Ericksen.Phase.KillingFlow
open scoped ContDiff
noncomputable section

/-- Squared Cartesian energy is nonnegative in the coordinate representation. -/
theorem cartesian_energy_nonneg (v : V) : 0≤dot v v :=
  Finset.sum_nonneg fun _ _=>mul_self_nonneg _

/-- The cross-product square gives Cauchy–Schwarz for the measured Cartesian dot. -/
theorem cartesian_reading_sq_le (u v : V) : (dot u v)^2≤dot u u*dot v v := by
  have h:=cartesian_energy_nonneg (crossProduct u v)
  change 0≤dotProduct (crossProduct u v) (crossProduct u v) at h
  rw [cross_dot_cross,dotProduct_comm v u] at h
  change (dotProduct u v)^2≤dotProduct u u*dotProduct v v
  nlinarith

/-- At a fixed proper similarity the speed squared lies between r² and
(1+|spin|²)r², uniformly even on the spin axis. -/
theorem proper_field_energy_bounds (Y : Generator 1) (q x : V) (center : Y.field q=0) :
    let v:=x-q
    dot v v≤dot (Y.field x) (Y.field x) ∧
      dot (Y.field x) (Y.field x)≤(1+dot Y.spin Y.spin)*dot v v := by
  let v:=x-q
  have ort:=Y.skew v v
  change dotProduct (Y.rotation v) v+dotProduct v (Y.rotation v)=0 at ort
  have expand : dot (Y.field x) (Y.field x)=dot v v+dot (Y.rotation v) (Y.rotation v) := by
    rw [proper_centered_velocity Y q x center]
    change dotProduct (v+Y.rotation v) (v+Y.rotation v)=_
    rw [add_dotProduct,dotProduct_add,dotProduct_add]
    change _=dotProduct v v+dotProduct (Y.rotation v) (Y.rotation v)
    linarith
  have h : dot (Y.rotation v) (Y.rotation v)≤dot Y.spin Y.spin*dot v v := by
    change dotProduct (Y.rotation v) (Y.rotation v)≤_
    rw [Y.rotation_eq_cross,cross_dot_cross,dotProduct_comm v Y.spin]
    change _≤dotProduct Y.spin Y.spin*dotProduct v v
    nlinarith [sq_nonneg (dotProduct Y.spin v)]
  dsimp only;rw [expand]
  exact ⟨le_add_of_nonneg_right (cartesian_energy_nonneg _),by dsimp only [v] at *;linarith⟩

/-- Squared tangential change of log radius costs at most the squared
Cartesian displacement divided by the squared radius. -/
theorem log_radius_energy_bound (q x v : V) (away : x≠q) :
    (fderiv ℝ (centeredLogRadius q) x v)^2*dot (x-q) (x-q)≤dot v v := by
  let a:=dot (x-q) (x-q)
  have pos : 0<a:=lt_of_le_of_ne (cartesian_energy_nonneg _) (fun h=>away (sub_eq_zero.mp (dotProduct_self_eq_zero.mp h.symm)))
  rw [(centered_log_radius_jet q x away).2]
  change (dot (x-q) v/a)^2*a≤_
  rw [show (dot (x-q) v/a)^2*a=(dot (x-q) v)^2/a by field_simp;ring]
  exact (div_le_iff₀ pos).mpr ((cartesian_reading_sq_le _ _).trans_eq (mul_comm ..))

/-- Subtracting the radial multiple of the proper generator increases
squared energy by at most a constant depending only on the spin. -/
theorem orbit_residual_upper (Y : Generator 1) (q x v : V) (center : Y.field q=0) (away : x≠q) :
    let a:=fderiv ℝ (centeredLogRadius q) x v
    let k:=1+dot Y.spin Y.spin
    dot (v-a • Y.field x) (v-a • Y.field x)≤2*(1+k)*dot v v := by
  let a:=fderiv ℝ (centeredLogRadius q) x v
  let b:=a • Y.field x
  let k:=1+dot Y.spin Y.spin
  have hk : 0≤k:=by dsimp [k];linarith [cartesian_energy_nonneg Y.spin]
  have h1:=mul_le_mul_of_nonneg_left (proper_field_energy_bounds Y q x center).2 (sq_nonneg a)
  have h2:=mul_le_mul_of_nonneg_left (log_radius_energy_bound q x v away) hk
  have hb : dot b b≤k*dot v v := by
    change dotProduct (a • _) (a • _)≤_
    rw [smul_dotProduct,dotProduct_smul]
    change a*(a*dot (Y.field x) (Y.field x))≤_
    change a^2*dot (Y.field x) (Y.field x)≤a^2*(k*dot (x-q) (x-q)) at h1
    change k*(a^2*dot (x-q) (x-q))≤_ at h2
    linarith
  have hn:=cartesian_energy_nonneg (v+b)
  change 0≤dotProduct (v+b) (v+b) at hn
  rw [add_dotProduct,dotProduct_add,dotProduct_add] at hn
  change dotProduct (v-b) (v-b)≤2*(1+k)*dotProduct v v
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub]
  change dotProduct b b≤k*dotProduct v v at hb
  linarith

end
end Ericksen.OneTwist
