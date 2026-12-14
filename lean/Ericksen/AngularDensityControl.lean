import Ericksen.Cartesian
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace Ericksen.Plane.Dilation
noncomputable section
open Matrix Local Cartesian

/-- Slope coordinates on the positive first-coordinate hemisphere, with orthonormal differential at the axis. -/
def hemisphereSlopeMark (z : ℝ×ℝ) : V :=
  let h:=(Real.sqrt (1+z.1^2+z.2^2))⁻¹
  ![h,h*z.1,h*z.2]

/-- The section lies on the round unit sphere and has positive first coordinate. -/
theorem hemisphere_slope_unit (z : ℝ×ℝ) :
    dotProduct (hemisphereSlopeMark z) (hemisphereSlopeMark z)=1 ∧ 0<hemisphereSlopeMark z 0 := by
  have pos : 0<1+z.1^2+z.2^2:=by positivity
  have h:=Real.sq_sqrt pos.le
  constructor
  · simp [hemisphereSlopeMark,dotProduct,Fin.sum_univ_three]
    field_simp
    nlinarith only [h]
  · simpa [hemisphereSlopeMark] using inv_pos.mpr (Real.sqrt_pos.mpr pos)

/-- The tangent vectors of the slope chart at its center are the second and third
Cartesian unit vectors. Its round area density there is one. -/
theorem hemisphere_slope_tangent (v : ℝ×ℝ) :
    fderiv ℝ hemisphereSlopeMark 0 v=(![0,v.1,v.2] : V) := by
  let u:=ContinuousLinearMap.fst ℝ ℝ ℝ;let w:=ContinuousLinearMap.snd ℝ ℝ ℝ
  have a:=u.hasFDerivAt (x:=(0:ℝ×ℝ));have b:=w.hasFDerivAt (x:=(0:ℝ×ℝ))
  have rad:=(((a.mul a).const_add 1).add (b.mul b))
  have rt:=rad.sqrt (by norm_num [u,w])
  have h:=(hasDerivAt_inv (x:=Real.sqrt (1+u 0*u 0+w 0*w 0)) (by norm_num [u,w])).comp_hasFDerivAt 0 rt
  have all : HasFDerivAt hemisphereSlopeMark (ContinuousLinearMap.pi (![0,u,w] : Fin 3→(ℝ×ℝ)→L[ℝ]ℝ)) 0 := by
    apply hasFDerivAt_pi.mpr
    intro i;fin_cases i
    · simpa [hemisphereSlopeMark,u,w,pow_two,Function.comp_def] using h
    · simpa [hemisphereSlopeMark,u,w,pow_two,Function.comp_def] using h.mul a
    · simpa [hemisphereSlopeMark,u,w,pow_two,Function.comp_def,Matrix.cons_val_two] using h.mul b
  rw [all.fderiv]
  ext i;fin_cases i <;> simp [u,w,Matrix.cons_val_two]

/-- For the isochoric affine map with simple stretches 2, 1, 1/2, read the output
ray in slope coordinates. A common radial normalization cancels from the ratios. -/
def diagonalForwardAngles (z : ℝ×ℝ) : ℝ×ℝ :=
  let n:=hemisphereSlopeMark z;let y:=(diagonal (![2,1,1/2] : V)).mulVec n
  (y 1/y 0,y 2/y 0)

/-- The actual output slope map is linear in this chart, with factors one half and one quarter. -/
theorem diagonal_forward_angles (z : ℝ×ℝ) : diagonalForwardAngles z=(z.1/2,z.2/4) := by
  have pos : 0<1+z.1^2+z.2^2:=by positivity
  have nz:=(Real.sqrt_pos.mpr pos).ne'
  ext <;> simp [diagonalForwardAngles,hemisphereSlopeMark,mulVec_diagonal,nz] <;> field_simp <;> ring

/-- At the fixed axis the angular round Jacobian is 1/8, the image radius is 2,
and the physical determinant is one. The positive and negative cube weights differ. -/
theorem diagonal_round_countercontrol :
    (diagonal (![2,1,1/2] : V)).det=1 ∧ diagonalForwardAngles 0=0 ∧
    Real.sqrt (dotProduct ((diagonal (![2,1,1/2] : V)).mulVec (hemisphereSlopeMark 0))
      ((diagonal (![2,1,1/2] : V)).mulVec (hemisphereSlopeMark 0)))=2 ∧
    (fderiv ℝ diagonalForwardAngles 0).det=1/8 ∧ (1/8:ℝ)≠2^3 := by
  let L:=((1/2:ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((1/4:ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have eq : diagonalForwardAngles=fun z=>L z:=funext fun z=>by rw [diagonal_forward_angles];ext <;> simp [L] <;> ring
  refine ⟨by rw [det_diagonal,Fin.prod_univ_three];change 2*1*(1/2:ℝ)=1;norm_num,by rw [diagonal_forward_angles];norm_num,?_,?_,by norm_num⟩
  · norm_num [hemisphereSlopeMark,dotProduct,Fin.sum_univ_three,mulVec_diagonal,Matrix.cons_val_two]
    exact (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).2 (by norm_num)
  · rw [eq,L.fderiv]
    change LinearMap.det L.toLinearMap=_
    rw [←LinearMap.det_toMatrix (Basis.finTwoProd ℝ)]
    norm_num [L,det_fin_two,LinearMap.toMatrix_apply,Basis.coe_finTwoProd_repr,-LinearMap.det_toMatrix]

end
end Ericksen.Plane.Dilation
