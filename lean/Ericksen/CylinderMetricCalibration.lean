import Ericksen.CylindricalForceRay
import Ericksen.LogShearChart

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian OrbitPair Meridian

/-- A positive, unimodular cylindrical block with principal axis has
an F5 parameter realization with positive radial, angular and height scales. -/
theorem fit_cylinder_metric (l u b e : ℝ) (pb : 0<b) (pe : 0<e)
    (det : (l*b-u^2)*e=1) :
    ∃ A M K E : ℝ,0<A ∧ A^2*M*E=1 ∧
      (logShearBlock A M K E).transpose*logShearBlock A M K E=symTensor l u 0 b 0 e := by
  let A:=Real.sqrt (1/(b*e))
  let E:=Real.sqrt e
  have ha : A^2=1/(b*e) := Real.sq_sqrt (by positivity)
  have he : E^2=e := Real.sq_sqrt pe.le
  have pos : 0<A := Real.sqrt_pos.2 (by positivity)
  have coeff (x : ℝ) : A^2*(x*E)^2=x^2/b := by rw [mul_pow,ha,he]; field_simp; ring
  have vol : A^2*(b*E)*E=1 := by calc
    _ = A^2*b*E^2 := by ring
    _ = 1 := by rw [ha,he]; field_simp
  have rr : A*A+(A*(u*E))*(A*(u*E))=l := by
    calc
      _=A^2+A^2*(u*E)^2 := by ring
      _=l := by rw [coeff,ha]; field_simp; linear_combination -b*det
  have cross : (A*(u*E))*(A*(b*E))=u := by linear_combination u*vol
  have tang : (A*(b*E))*(A*(b*E))=b := by linear_combination b*vol
  refine ⟨A,b*E,u*E,E,pos,vol,?_⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [logShearBlock,symTensor,mul_apply,Fin.sum_univ_three,rr,cross,tang,mul_comm (A*(b*E)) (A*(u*E)),
      show E*E=e by linear_combination he]

/-- Smoothness of the Cartesian logarithmic model at a positive radius. -/
theorem log_model_smooth (A M K E : ℝ) {q : V} (pos : 0<q 0) :
    ContDiffAt ℝ 2 (cylinderProfile A M K E 0 (fun _=>0)) q := by
  have pr (i : Fin 3) : ContDiffAt ℝ 2 (fun x : V=>x i) q :=
    (ContinuousLinearMap.proj (R:=ℝ) i : V →L[ℝ] ℝ).contDiff.contDiffAt
  have ang : ContDiffAt ℝ 2 (fun x : V=> M*x 1+K*Real.log (x 0)+0) q := ((contDiffAt_const.mul (pr 1)).add (contDiffAt_const.mul ((pr 0).log pos.ne'))).add (contDiffAt_const (c:=(0:ℝ)))
  apply contDiffAt_pi.mpr; intro i; fin_cases i
  · exact (contDiffAt_const.mul (pr 0)).mul ang.cos
  · exact (contDiffAt_const.mul (pr 0)).mul ang.sin
  · exact (contDiffAt_const.mul (pr 2)).add contDiffAt_const

/-- In polar parameters the F5 model pulls its constant physical block
back by the two angular scale factors. -/
theorem log_model_polar_metric (A M K E : ℝ) {q : V} (pos : 0<q 0) :
    let F:=cylinderProfile A M K E 0 (fun _=>0)
    pullMetric F q=(F3.scaleColumns (q 0)).transpose*
      ((logShearBlock A M K E).transpose*logShearBlock A M K E)*F3.scaleColumns (q 0) := by
  let F:=cylinderProfile A M K E 0 (fun _=>0)
  have sm:=log_model_smooth A M K E pos
  have cancel : F3.scaleColumns (q 0)⁻¹*F3.scaleColumns (q 0)=1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [F3.scaleColumns,mul_apply,Fin.sum_univ_three,one_apply,pos.ne']
  have e:=congrArg (fun T : Mat => T*F3.scaleColumns (q 0))
    (cylinder_profile_jac A M K E 0 (fun _=>0) pos (differentiableAt_const 0))
  simp only [Matrix.mul_assoc,cancel,mul_one,deriv_const] at e
  change jac F q=F3.rotation _*(logShearBlock A M K E*F3.scaleColumns (q 0)) at e
  change pullMetric F q=_
  rw [pullMetric,chartJac_eq (sm.differentiableAt (by norm_num)),e,transpose_mul,transpose_mul]
  simp only [Matrix.mul_assoc,←Matrix.mul_assoc (F3.rotation _).transpose,F3.rotation_transpose_mul,one_mul]

end
end Ericksen.Plane
