import Ericksen.PlaneDevelopment
import Ericksen.F3Chart

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian
open scoped ContDiff

/-- The log-radius and angle of a planar exponential development are linear in its two parameters. -/
def expParameters (P Q S T E R : ℝ) (z : V) : V :=
  ![R*Real.exp (P*z 0+Q*z 1),S*z 0+T*z 1,E*z 2]

def expDevelopment (P Q S T E R : ℝ) (z : V) : V :=
  F3.source (expParameters P Q S T E R z)

private abbrev πi (j : Fin 3) := (ContinuousLinearMap.proj j : V →L[ℝ] ℝ)

/-- The radius, unwrapped angle and axial coordinate are smooth, including the one-slope cases. -/
theorem parameters_smooth (P Q S T E R : ℝ) (z : V) : ContDiffAt ℝ 2 (expParameters P Q S T E R) z := by
  have sm (i : Fin 3) : ContDiffAt ℝ 2 (πi i) z := (πi i).contDiff.contDiffAt
  apply contDiffAt_pi.mpr; intro i; fin_cases i
  · exact contDiffAt_const.mul (((contDiffAt_const.mul (sm 0)).add (contDiffAt_const.mul (sm 1))).exp)
  · exact (contDiffAt_const.mul (sm 0)).add (contDiffAt_const.mul (sm 1))
  · exact contDiffAt_const.mul (sm 2)

/-- Smooth Cartesian cylindrical development. -/
theorem cylinder_smooth (z : V) : ContDiffAt ℝ 2 F3.source z := by
  have sm (i : Fin 3) : ContDiffAt ℝ 2 (πi i) z := (πi i).contDiff.contDiffAt
  apply contDiffAt_pi.mpr; intro i; fin_cases i
  · exact (sm 0).mul (sm 1).cos
  · exact (sm 0).mul (sm 1).sin
  · exact sm 2

/-- Differential of the exponential parameters before passing to Cartesian coordinates. -/
theorem parameters_jac (P Q S T E R : ℝ) (z : V) :
    let r:=R*Real.exp (P*z 0+Q*z 1)
    jac (expParameters P Q S T E R) z=!![r*P,r*Q,0;S,T,0;0,0,E] := by
  let proj (i : Fin 3) := (πi i).hasFDerivAt (x:=z)
  have dr := (((proj 0).const_mul P).add ((proj 1).const_mul Q)).exp.const_mul R
  have da := ((proj 0).const_mul S).add ((proj 1).const_mul T)
  have dz := (proj 2).const_mul E
  have dg : HasFDerivAt (expParameters P Q S T E R)
      (ContinuousLinearMap.pi (![_,_,_] : Fin 3 → V →L[ℝ] ℝ)) z :=
    hasFDerivAt_pi.mpr (fun i => by fin_cases i; exact dr; exact da; exact dz)
  ext i j; fin_cases i <;> fin_cases j <;> simp [jac,dg.fderiv,πi,basisVector,smul_eq_mul] <;> ring

/-- Cartesian Jacobian of the exponential development expressed in its moving orthonormal polar frame. -/
theorem development_jac (P Q S T E R : ℝ) (z : V) :
    let r:=R*Real.exp (P*z 0+Q*z 1)
    jac (expDevelopment P Q S T E R) z=F3.rotation (S*z 0+T*z 1)*!![r*P,r*Q,0;r*S,r*T,0;0,0,E] := by
  let t:=expParameters P Q S T E R z
  change jac (F3.source ∘ expParameters P Q S T E R) z=_
  rw [jac_comp _ _ _ ((cylinder_smooth t).differentiableAt (by norm_num)) ((parameters_smooth P Q S T E R z).differentiableAt (by norm_num)),
    F3.source_jac,parameters_jac,Matrix.mul_assoc]
  congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [F3.scaleColumns,expParameters,mul_apply,Fin.sum_univ_three]

/-- Metric coefficients of the actual exponential map in the common parameters. -/
theorem development_gram (P Q S T E R : ℝ) (z : V) :
    let r:=R*Real.exp (P*z 0+Q*z 1)
    pullMetric (expDevelopment P Q S T E R) z=
      !![r^2*(P^2+S^2),r^2*(P*Q+S*T),0;r^2*(P*Q+S*T),r^2*(Q^2+T^2),0;0,0,E^2] := by
  have sm : ContDiffAt ℝ 2 (expDevelopment P Q S T E R) z := (cylinder_smooth _).comp z (parameters_smooth P Q S T E R z)
  rw [pullMetric,chartJac_eq (sm.differentiableAt (by norm_num)),development_jac,transpose_mul]
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (F3.rotation _).transpose,F3.rotation_transpose_mul,one_mul]
  ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply,Fin.sum_univ_three] <;> ring

/-- The two plane stretches determine the angular multiplier and the log-radius shear. -/
def angleMultiplier (P Q l : ℝ) := (P^2*l+Q^2/l)/(P^2+Q^2)
def angleShear (P Q l : ℝ) := P*Q*(l-l⁻¹)/(P^2+Q^2)

/-- Elimination of both planar coordinates, allowing either slope to vanish. -/
theorem angle_elimination {P Q l : ℝ} (nonzero : P^2+Q^2≠0) (hl : l≠0) (x y : ℝ) :
    angleMultiplier P Q l*(-Q*x+P*y)+angleShear P Q l*(P*x+Q*y)=(-Q/l)*x+(P*l)*y := by
  unfold angleMultiplier angleShear; field_simp [nonzero,hl]; ring

/-- The multiplier is strictly positive for positive stretch ratio and a nonconstant exponent. -/
theorem multiplier_positive {P Q l : ℝ} (h : 0<P^2+Q^2) (hl : 0<l) : 0<angleMultiplier P Q l := by
  apply div_pos _ h
  by_cases p : P=0
  · rw [p] at h ⊢; simp only [zero_pow (by decide : 2≠0),zero_add,zero_mul] at h ⊢; exact div_pos h hl
  · exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_ne_zero p) hl) (div_nonneg (sq_nonneg _) hl.le)

/-- Radius-scaling and volume relations for the two exponential developments with planar stretches a and b. -/
theorem spiral_scales {P Q a b : ℝ} (h : 0<P^2+Q^2) (pa : 0<a) (pb : 0<b) :
    let l:=b/a; let M:=angleMultiplier P Q l; let A:=Real.sqrt (a*b/M)
    0<A ∧ A^2*M=a*b ∧ A^2*(P^2+(Q/l)^2)=a^2*(P^2+Q^2) ∧
    A^2*(Q^2+(P*l)^2)=b^2*(P^2+Q^2) := by
  let l:=b/a; let M:=angleMultiplier P Q l; let A:=Real.sqrt (a*b/M)
  have pm : 0<M:=multiplier_positive h (div_pos pb pa)
  have p:=div_pos (mul_pos pa pb) pm
  have sq : A^2=a*b/M := Real.sq_sqrt p.le
  refine ⟨Real.sqrt_pos.mpr p,?_,?_,?_⟩
  · change A^2*M=a*b; rw [sq,div_mul_cancel₀ _ pm.ne']
  · change A^2*_=_
    rw [sq]; field_simp [pm.ne']; dsimp [M,angleMultiplier,l]; field_simp [h.ne',pa.ne',pb.ne']; ring
  · change A^2*_=_
    rw [sq]; field_simp [pm.ne']; dsimp [M,angleMultiplier,l]; field_simp [h.ne',pa.ne',pb.ne']; ring

end
end Ericksen.Plane
