import Ericksen.LogShearChart
import Ericksen.ScrewPitchCalibration

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix Meridian

/-- The pitch control as a placement from polar parameters into Cartesian space.
The parameter h is the axial advance per unit material angle. -/
def pitchControl (a κ σ b h : ℝ) (q : V) : V :=
  cyl (a*q 0) (κ*q 1+σ*Real.log (q 0)) (b*q 2+h*q 1)

/-- Differential in the two unit cylindrical frames, with u the axial shear
per unit circumferential length. -/
def pitchBlock (a κ σ b u : ℝ) : Mat := !![a,0,0; a*σ,a*κ,0;0,u,b]

/-- The actual derivative of the control in the polar chart gives the
signed pitch entry h/r. The parameter-to-unit-frame factors are explicit. -/
theorem pitch_control_jac (a κ σ b h : ℝ) {q : V} (hr : 0<q 0) :
    jac (pitchControl a κ σ b h) q * F3.scaleColumns ((q 0)⁻¹) =
      F3.rotation (κ*q 1+σ*Real.log (q 0))*pitchBlock a κ σ b (h/q 0) := by
  let pr := fun i : Fin 3 => (ContinuousLinearMap.proj i : V →L[ℝ] ℝ)
  have rad := ((pr 0).hasFDerivAt (x:=q)).const_mul a
  have angle := (((pr 1).hasFDerivAt (x:=q)).const_mul κ).add
    (((Real.hasDerivAt_log hr.ne').comp_hasFDerivAt q (pr 0).hasFDerivAt).const_mul σ)
  have height := (((pr 2).hasFDerivAt (x:=q)).const_mul b).add (((pr 1).hasFDerivAt (x:=q)).const_mul h)
  unfold pitchControl
  rw [F3.cylJac (fun y => a*y 0) (fun y => κ*y 1+σ*Real.log (y 0)) (fun y => b*y 2+h*y 1) q rad angle height,
    Matrix.mul_assoc]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pr,pitchBlock,F3.scaleColumns,mul_apply,Fin.sum_univ_three,basisVector,hr.ne'] <;>
    field_simp <;> ring

/-- Differentiation of an actual local Cartesian realization on an open
polar sector recovers the same block in the moving orthonormal frames. -/
theorem pitch_control_cartesian_gradient {f : V → V} {q : V} {a κ σ b h : ℝ}
    (hr : 0<q 0) (df : DifferentiableAt ℝ f (F3.source q))
    (agree : f ∘ F3.source =ᶠ[𝓝 q] pitchControl a κ σ b h) :
    jac f (F3.source q) = F3.rotation (κ*q 1+σ*Real.log (q 0))*
      pitchBlock a κ σ b (h/q 0)*(F3.rotation (q 1)).transpose := by
  have chain : jac f (F3.source q)*jac F3.source q=jac (pitchControl a κ σ b h) q := by
    rw [←jac_comp _ _ _ df ((F3.source_smooth q).differentiableAt le_rfl)]
    ext i j; exact congrArg (fun L : V →L[ℝ] V => L (basisVector j) i) agree.fderiv_eq
  have cancel : F3.scaleColumns (q 0)*F3.scaleColumns ((q 0)⁻¹)=1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [F3.scaleColumns,mul_apply,Fin.sum_univ_three,one_apply,hr.ne']
  have eq := congrArg (fun B : Mat => B*F3.scaleColumns ((q 0)⁻¹)) chain
  dsimp only at eq
  rw [F3.source_jac,Matrix.mul_assoc,Matrix.mul_assoc,cancel,mul_one,pitch_control_jac _ _ _ _ _ hr] at eq
  rw [←eq,Matrix.mul_assoc,mul_eq_one_comm.mp (F3.rotation_transpose_mul _),mul_one]

/-- Any independent prescribed pair of pitch variations is realized by the
polar parameter control, with source angular rate w and target rate κ w. -/
theorem pitch_control_screw_orbit (a κ σ b w pg pc ε r θ z τ : ℝ) (nw : w≠0) :
    pitchControl a κ σ b (ε*((pc-b*pg)/w)) ![r,θ+w*τ,z+ε*pg*τ] =
      cyl (a*r) ((κ*θ+σ*Real.log r)+(κ*w)*τ) ((b*z+ε*((pc-b*pg)/w)*θ)+ε*pc*τ) := by
  unfold pitchControl
  simp only [cons_val_zero,cons_val_one,cons_val_two]
  congr 1 <;> field_simp [nw] <;> ring

/-- The control determinant equals the unperturbed volume factor exactly
for every value of the tilt of the axial row. -/
theorem pitch_block_det (a κ σ b u : ℝ) : (pitchBlock a κ σ b u).det=a^2*κ*b := by
  simp [pitchBlock,det_fin_three,pow_two,mul_assoc]

/-- The physical unit-frame material Gram on the regular polar sector is
the Gram of the control block. -/
theorem pitch_control_gram (a κ σ b h : ℝ) {q : V} (hr : 0<q 0) :
    cylindricalGram (pitchControl a κ σ b h) q =
      (pitchBlock a κ σ b (h/q 0)).transpose*pitchBlock a κ σ b (h/q 0) := by
  rw [cylindricalGram,pitch_control_jac _ _ _ _ _ hr,transpose_mul,Matrix.mul_assoc,
    ←Matrix.mul_assoc (F3.rotation _).transpose,F3.rotation_transpose_mul,one_mul]

end
end Ericksen.Plane.CylinderModes
