import Ericksen.PlaneFamily
import Ericksen.PlaneReciprocal

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian
open scoped ContDiff

/-- Unit-area principal-coordinate metric, with the two planar stretches and the axial stretch explicit. -/
def principalMetric (w : ℝ → ℝ → ℝ) (a b E : ℝ) (z : V) : Mat :=
  let s:=w (z 0) (z 1)
  !![a^2/s,0,0;0,b^2*s,0;0,0,E^2]

/-- Based inverse of the separated coordinate integral, with a continuous affine primitive at zero slope. -/
def coordinateIntegral (x n s t : ℝ) :=
  if s=0 then x+n*t else x+n*(Real.exp (s*t)-1)/s

/-- Both slope cases have the same exponential derivative. -/
theorem coordinate_integral_deriv (x n s t : ℝ) :
    HasDerivAt (coordinateIntegral x n s) (n*Real.exp (s*t)) t := by
  by_cases zero : s=0
  · subst s; rw [show coordinateIntegral x n 0=(fun t => x+n*t) by funext u; simp [coordinateIntegral]]
    simpa only [zero_mul,Real.exp_zero,mul_one,id_eq] using (((hasDerivAt_id t).const_mul n).const_add x)
  · unfold coordinateIntegral; simp only [if_neg zero]
    convert ((((((hasDerivAt_id t).const_mul s).exp).sub_const 1).const_mul n).div_const s).const_add x using 1
    field_simp; ring

/-- The affine numerator or denominator along its new coordinate. -/
theorem coordinate_integral_value (x s b t : ℝ) :
    s*coordinateIntegral x (s*x+b) s t+b=(s*x+b)*Real.exp (s*t) := by
  by_cases zero : s=0
  · simp [zero]
  · unfold coordinateIntegral; rw [if_neg zero]; field_simp; ring

private theorem integral_smooth (x n s t : ℝ) : ContDiffAt ℝ 2 (coordinateIntegral x n s) t := by
  by_cases z : s=0
  · rw [show coordinateIntegral x n s=(fun t => x+n*t) by funext u; simp [coordinateIntegral,z]]
    exact contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)
  · rw [show coordinateIntegral x n s=(fun t => x+n*(Real.exp (s*t)-1)*s⁻¹) by funext u; simp [coordinateIntegral,z,div_eq_mul_inv]]
    exact contDiffAt_const.add ((contDiffAt_const.mul (((contDiffAt_const.mul contDiffAt_id).exp).sub contDiffAt_const)).mul contDiffAt_const)

/-- Product coordinate change for the separated horizontal metric. -/
def integratedParameters (o : V) (n d p q : ℝ) (z : V) : V :=
  ![coordinateIntegral (o 0) n p (z 0),coordinateIntegral (o 1) d q (z 1),o 2+z 2]

theorem integrated_origin (o : V) (n d p q : ℝ) : integratedParameters o n d p q 0=o := by
  funext i; fin_cases i <;> simp [integratedParameters,coordinateIntegral]

theorem integrated_smooth (o : V) (n d p q : ℝ) (z : V) : ContDiffAt ℝ 2 (integratedParameters o n d p q) z := by
  let πi (i : Fin 3) := (ContinuousLinearMap.proj i : V →L[ℝ] ℝ)
  apply contDiffAt_pi.mpr; intro i; fin_cases i
  · exact (integral_smooth _ _ _ _).comp z (πi 0).contDiff.contDiffAt
  · exact (integral_smooth _ _ _ _).comp z (πi 1).contDiff.contDiffAt
  · exact contDiffAt_const.add (πi 2).contDiff.contDiffAt

theorem integrated_jac (o : V) (n d p q : ℝ) (z : V) : jac (integratedParameters o n d p q) z=
    Matrix.diagonal (![n*Real.exp (p*z 0),d*Real.exp (q*z 1),1] : V) := by
  let πi (i : Fin 3) := (ContinuousLinearMap.proj i : V →L[ℝ] ℝ)
  have dx:=(coordinate_integral_deriv (o 0) n p (z 0)).comp_hasFDerivAt z (πi 0).hasFDerivAt
  have dy:=(coordinate_integral_deriv (o 1) d q (z 1)).comp_hasFDerivAt z (πi 1).hasFDerivAt
  have dh : HasFDerivAt (integratedParameters o n d p q)
      (ContinuousLinearMap.pi (![_,_,_] : Fin 3 → V →L[ℝ] ℝ)) z :=
    hasFDerivAt_pi.mpr (fun i => by fin_cases i; exact dx; exact dy; exact (πi 2).hasFDerivAt.const_add (o 2))
  ext i j; fin_cases i <;> fin_cases j <;> simp [jac,dh.fderiv,πi,basisVector,Matrix.diagonal]

private theorem pull_comp (F G : V → V) {z : V} (sF : DifferentiableAt ℝ F (G z)) (sG : DifferentiableAt ℝ G z) :
    pullMetric (F ∘ G) z=(jac G z).transpose*pullMetric F (G z)*jac G z := by
  simp only [pullMetric,chartJac_eq (sF.comp z sG),jac_comp _ _ _ sF sG,chartJac_eq sF,transpose_mul,Matrix.mul_assoc]

/-- The rational Lamé coefficient gives the common exponential factor of a physical metric under its explicit based reparametrization. -/
theorem integrate_separated_metric (F : V → V) (o : V) (w : ℝ → ℝ → ℝ)
    (a b E p B q D : ℝ) (sm : ContDiffAt ℝ 2 F o)
    (posN : 0<p*o 0+B) (posD : 0<q*o 1+D)
    (shape : ∀ᶠ z in 𝓝 o,w (z 0) (z 1)=(p*z 0+B)/(q*z 1+D))
    (metric : pullMetric F =ᶠ[𝓝 o] principalMetric w a b E) :
    let n:=p*o 0+B; let d:=q*o 1+D; let G:=integratedParameters o n d p q
    pullMetric (F ∘ G) =ᶠ[𝓝 0] expMetric (p/2) (q/2) (n*d) a b E := by
  let n:=p*o 0+B; let d:=q*o 1+D; let G:=integratedParameters o n d p q
  have tend : Tendsto G (𝓝 0) (𝓝 o) := by simpa only [G,integrated_origin] using
    (integrated_smooth o n d p q 0).continuousAt.tendsto
  filter_upwards [tend.eventually shape,tend.eventually metric,tend.eventually (sm.eventually (by norm_num))] with z law gram reg
  have nz (r : ℝ) := (Real.exp_pos r).ne'
  have W : (Real.exp (p/2*z 0+q/2*z 1))^2=Real.exp (p*z 0)*Real.exp (q*z 1) := by
    rw [sq,← Real.exp_add,← Real.exp_add]; congr 1; ring
  rw [pull_comp F G (reg.differentiableAt (by norm_num)) (by exact (integrated_smooth _ _ _ _ _ _).differentiableAt (by norm_num)),gram]
  change (jac G z).transpose*principalMetric w a b E (G z)*jac G z=_
  unfold principalMetric; rw [law]
  have zn : p*G z 0+B=n*Real.exp (p*z 0) := coordinate_integral_value _ _ _ _
  have zd : q*G z 1+D=d*Real.exp (q*z 1) := coordinate_integral_value _ _ _ _
  rw [zn,zd,show jac G z=_ from integrated_jac _ _ _ _ _ z,diagonal_transpose]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [expMetric,W,Matrix.mul_apply,Fin.sum_univ_three,Matrix.diagonal] <;>
    field_simp [show n≠0 from posN.ne',show d≠0 from posD.ne',nz] <;> ring

end
end Ericksen.Plane
