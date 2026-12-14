import Ericksen.SphericalHessianTrace
import Ericksen.SphereChart

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- Rows are the unit radius, increasing colatitude, and increasing
azimuth in the usual polar coordinates about the third axis. -/
def polarDirections (θ φ : ℝ) : Mat :=
  !![Real.sin θ*Real.cos φ,Real.sin θ*Real.sin φ,Real.cos θ;
     Real.cos θ*Real.cos φ,Real.cos θ*Real.sin φ,-Real.sin θ;
     -Real.sin φ,Real.cos φ,0]

/-- An orthogonal change of physical ruler carries the three polar frame
directions to an orthonormal row frame. -/
theorem polar_directions_orthogonal (U : Mat) (o : U.transpose*U=1) (θ φ : ℝ) :
    let B : Mat:=fun i=>U.mulVec (polarDirections θ φ i)
    B.transpose*B=1 := by
  intro B
  have E : polarDirections θ φ=(F4.axes θ φ).transpose:=by
    ext i j;fin_cases i <;> fin_cases j <;> simp [polarDirections,F4.axes,F3.rotation,mul_apply,Fin.sum_univ_three,mul_comm]
  have eq : B=(U*F4.axes θ φ).transpose:=by ext i j;simp only [B,E,mulVec,dotProduct,transpose_apply,mul_apply]
  rw [eq,transpose_transpose,transpose_mul,Matrix.mul_assoc,←Matrix.mul_assoc (F4.axes θ φ),mul_eq_one_comm.mp (F4.axes_orth θ φ),one_mul,mul_eq_one_comm.mp o]

/-- Meridional velocity and acceleration of the radial direction. -/
theorem polar_meridian_jets (θ φ : ℝ) :
    HasDerivAt (fun s=>polarDirections s φ 0) (polarDirections θ φ 1) θ ∧
    HasDerivAt (fun s=>polarDirections s φ 1) (-polarDirections θ φ 0) θ := by
  constructor <;> apply hasDerivAt_pi.mpr <;> intro i <;> fin_cases i
  all_goals simp [polarDirections]
  all_goals first | exact (Real.hasDerivAt_sin θ).mul_const _ | exact Real.hasDerivAt_cos θ |
    exact (Real.hasDerivAt_sin θ).neg | simpa using (Real.hasDerivAt_cos θ).mul_const _

/-- Azimuthal velocity and acceleration at fixed colatitude. The
acceleration includes the meridional connection term. -/
theorem polar_azimuth_jets (θ φ : ℝ) :
    let S:=Real.sin θ;let C:=Real.cos θ;let E:=polarDirections θ φ
    HasDerivAt (fun s=>polarDirections θ s 0) (S • E 2) φ ∧
    HasDerivAt (fun s=>S • polarDirections θ s 2) (-(S^2) • E 0-(S*C) • E 1) φ := by
  dsimp only
  constructor <;> apply hasDerivAt_pi.mpr <;> intro i <;> fin_cases i
  all_goals simp [polarDirections,Pi.smul_apply,smul_eq_mul]
  · simpa using (Real.hasDerivAt_cos φ).const_mul (Real.sin θ)
  · exact (Real.hasDerivAt_sin φ).const_mul _
  · exact hasDerivAt_const _ _
  · convert ((Real.hasDerivAt_sin φ).const_mul (Real.sin θ)).neg using 1
    linear_combination -Real.sin θ*Real.cos φ*Real.sin_sq_add_cos_sq θ
  · convert (Real.hasDerivAt_cos φ).const_mul (Real.sin θ) using 1
    linear_combination -Real.sin θ*Real.sin φ*Real.sin_sq_add_cos_sq θ
  · convert hasDerivAt_const φ (0:ℝ) using 1;ring

/-- The unit axial spin acts on the radial and azimuthal velocities by
the first and second azimuthal derivatives, respectively. -/
theorem polar_spin_actions (θ φ : ℝ) :
    let S:=Real.sin θ;let C:=Real.cos θ;let E:=polarDirections θ φ
    crossProduct (basisVector 2) (E 0)=S • E 2 ∧
    crossProduct (basisVector 2) (S • E 2)=-(S^2) • E 0-(S*C) • E 1 := by
  dsimp only;constructor <;> ext i <;> fin_cases i
  all_goals simp [polarDirections,basisVector,crossProduct,Pi.smul_apply,smul_eq_mul]
  all_goals first | ring1 | linear_combination Real.sin θ*Real.cos φ*Real.sin_sq_add_cos_sq θ | linear_combination Real.sin θ*Real.sin φ*Real.sin_sq_add_cos_sq θ

/-- Actual point of a sphere of radius r in a translated and rotated ruler. -/
def shellPoint (p : V) (U : Mat) (r θ φ : ℝ) : V := p+r • U.mulVec (polarDirections θ φ 0)

/-- Azimuth and colatitude profile of the Cartesian scalar, with the
degree-two radial factor removed at the chosen physical radius. -/
def shellProfile (Q : V → ℝ) (p : V) (U : Mat) (r θ φ : ℝ) : ℝ := (r^2)⁻¹*Q (shellPoint p U r θ φ)

end
end Ericksen.Plane.Dilation
