import Ericksen.PressureResiduals

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Matrix PressureExpr

/-- Exact shear square and its two logarithmic derivatives in reciprocal coordinates.
All three formulas retain the factors from z=1/s. -/
theorem pressure_shear_readings (L K u s : ℝ) (nu : u≠0) (ns : s≠0) :
    let z:=s⁻¹; let E:=PressureExpr.read id u z;let h:=E (pressureH L K);let H:=shearSquare L K u s
    h=4*u^2*z*H ∧ E (pressureT L K)=4*u^2*shearSquareS L K u s ∧
    u*E (formalD true (pressureH L K))-2*h=4*u^3*z*shearSquareU L K u s := by
  dsimp only
  simp [pressureH,pressureT,pressureB,formalD,PressureExpr.read,PressureExpr.instSub,PressureExpr.instNeg,
    PressureExpr.instAdd,PressureExpr.instMul,PressureExpr.instOfNat,shearSquare,shearSquareS,shearSquareU,
    transverseS,transverseU,longitudinalS,longitudinalU,longitudinalShape,transverseShape]
  constructor
  · field_simp [nu,ns];ring
  constructor <;> field_simp [nu,ns] <;> ring

/-- The four entries of the regularized Cramer matrix and the equivalent
cleared determinant, under the original regular-value conditions. -/
theorem pressure_matrix_readings (L K u s : ℝ) (good : (u,s)∈regularRankValues L K) :
    let z:=s⁻¹;let E:=PressureExpr.read id u z;let h:=E (pressureH L K);let t:=E (pressureT L K)
    let m:=rankMatrix L K u s
    m 0 0= -8*E (pressureB L K)*z/u ∧ m 0 1= -t/(4*u^2*z) ∧
    m 1 0=u*(4*h-t)/(2*h) ∧ m 1 1=E (pressureG L K) ∧
    E (pressureDen L K)=8*u*z*h*m.det := by
  obtain ⟨nu,ps,nh,_⟩:=good
  have ns:=ps.ne'
  let z:=s⁻¹;let E:=PressureExpr.read id u z;let h:=E (pressureH L K);let t:=E (pressureT L K)
  let C:=rankMatrix L K u s
  have she:=pressure_shear_readings L K u s nu ns
  have nz : z≠0:=inv_ne_zero ns
  have he : h=4*u^2*z*shearSquare L K u s:=she.1
  have te : t=4*u^2*shearSquareS L K u s:=she.2.1
  have ne : h≠0:=by rw [he];positivity
  have a : C 0 0= -8*E (pressureB L K)*z/u:=by
    change 2*s*transverseS L K u s=_
    simp [pressureB,E,PressureExpr.read,transverseS,z];field_simp [ns,nu];ring
  have b : C 0 1= -t/(4*u^2*z):=by
    change -s*shearSquareS L K u s=_;rw [te];dsimp [z];field_simp [ns,nu] <;> ring
  have c : C 1 0=u*(4*h-t)/(2*h):=by
    change 2*u-u*s*shearSquareS L K u s/(2*shearSquare L K u s)=_
    rw [he,te];dsimp only [z];field_simp [ns,nu,nh];ring
  have d : C 1 1=E (pressureG L K):=by
    change -u*s*(longitudinalS L K u s+2*transverseS L K u s)-u*(longitudinalShape L K u s-transverseShape L K u s)-s/(2*u)=_
    simp [pressureG,pressureB,E,PressureExpr.read,longitudinalS,transverseS,longitudinalShape,transverseShape,z];field_simp [ns,nu];ring
  refine ⟨a,b,c,d,?_⟩
  change t*(4*h-t)-64*E (pressureB L K)*z*z*h*E (pressureG L K)=8*u*z*h*C.det
  rw [det_fin_two,a,b,c,d];field_simp [nu,nz,ne];ring

end
end Ericksen.Plane.Dilation
