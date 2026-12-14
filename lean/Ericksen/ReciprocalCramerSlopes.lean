import Ericksen.ReciprocalPressureData

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Matrix PressureExpr

/-- The reciprocal polynomials give both real Cramer slopes for arbitrary
pressure deviations on the regular locus. Their common denominator is nonzero. -/
theorem pressure_cramer_quotients (L K p q u s : ℝ) (good : (u,s)∈regularRankValues L K) :
    let z:=s⁻¹; let E:=PressureExpr.read id u z; let D:=E (pressureDen L K)
    let vals:=rankSlopes L K u s (2*L+p-6*u) (2*K+q-6/u)
    D≠0 ∧ vals 0=E (pressureA L K p q)/D ∧ vals 1=E (pressureK L K p q)/D := by
  let z:=s⁻¹;let E:=PressureExpr.read id u z
  let B:=E (pressureB L K);let H:=E (pressureH L K);let T:=E (pressureT L K)
  let G:=E (pressureG L K);let D:=E (pressureDen L K);let V:=q+p*(u+4*B*z)
  let C:=rankMatrix L K u s
  obtain ⟨m00,m01,m10,m11,de⟩:=pressure_matrix_readings L K u s good
  obtain ⟨nu,ps,nh,nd⟩:=good
  have ns:=ps.ne';have nz : z≠0:=inv_ne_zero ns
  have he : H=4*u^2*z*shearSquare L K u s:=(pressure_shear_readings L K u s nu ns).1
  have hn : H≠0:=by rw [he];positivity
  have de' : D=8*u*z*H*C.det:=de
  have den : D≠0:=by rw [de'];exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) nu) nz) hn) nd
  let F:=2*L-6*u-8*B*z
  have tr : transverseShape L K u s=1+4*B*z/u:=by
    simp [B,E,pressureB,PressureExpr.read,transverseShape,z];field_simp [nu,ns];ring
  have affine:=affine_cramer_values L K u s nu ns nh nd
  let base:=rankRhs L K u s (2*L-6*u) (2*K-6/u)
  let rhs:=rankRhs L K u s (2*L+p-6*u) (2*K+q-6/u)
  have f0 : (base 0*C 1 1-C 0 1*base 1)/C.det=F:=by
    have h:=congrFun affine 0
    change (base 0*C 1 1-C 0 1*base 1)/C.det=2*L-4*u-2*u*transverseShape L K u s at h
    rw [tr] at h;rw [h];dsimp [F];field_simp [nu];ring
  have f1 : (C 0 0*base 1-base 0*C 1 0)/C.det=2*u:=congrFun affine 1
  have dev0 : rhs 0=base 0-V/u:=by
    simp [rhs,base,rankRhs,tr,V];field_simp [nu];ring
  have dev1 : rhs 1=base 1+3*u*p/2:=by
    simp [rhs,base,rankRhs];ring
  have c00 : C 0 0= -8*B*z/u:=m00
  have c01 : C 0 1= -T/(4*u^2*z):=m01
  have c10 : C 1 0=u*(4*H-T)/(2*H):=m10
  have c11 : C 1 1=G:=m11
  refine ⟨den,?_,?_⟩
  · change (rhs 0*C 1 1-C 0 1*rhs 1)/C.det=(F*D-8*z*H*V*G+3*p*H*T)/D
    rw [dev0,dev1,div_eq_div_iff nd den]
    have h:=(div_eq_iff nd).mp f0
    linear_combination (norm:=(rw [de',c01,c11];field_simp [nu,nz];ring)) D*h
  · change (C 0 0*rhs 1-rhs 0*C 1 0)/C.det=(2*u*D-96*u*z*z*H*B*p+4*u*z*V*(4*H-T))/D
    rw [dev0,dev1,div_eq_div_iff nd den]
    have h:=(div_eq_iff nd).mp f1
    linear_combination (norm:=(rw [de',c00,c10];field_simp [nu,hn];ring)) D*h

end
end Ericksen.Plane.Dilation
