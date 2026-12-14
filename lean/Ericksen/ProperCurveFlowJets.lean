import Ericksen.ProperReciprocalGerm
import Ericksen.DevelopedLiftJets

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes KillingFlow
open private Ericksen.Phase.KillingFlow.deriv_at_of_two from Ericksen.BasedFlowJets

private def linStep (D : Generator 1) (t : ℝ) : V →L[ℝ] V :=
  Real.exp t • linearPart (sphereRotation 0 D.spin) t

private theorem step_zero (D : Generator 1) (v : V) : linStep D 0 v=v:=by simp [linStep,rotation_zero]

/-- Derivative of a homothetic rotation applied to a moving vector at
variable time. The time term uses the full increment I plus rotation. -/
theorem proper_moving_vector (D : Generator 1) {a : ℝ → V} {t : ℝ → ℝ} {r t' : ℝ} {a' : V}
    (da : HasDerivAt a a' r) (dt : HasDerivAt t t' r) :
    let L:=fun h=>Real.exp h • linearPart (sphereRotation 0 D.spin) h
    HasDerivAt (fun x=>L (t x) (a x)) (L (t r) a'+t' • properIncrement D (L (t r) (a r))) r := by
  let W:=sphereRotation 0 D.spin
  have op : ContDiff ℝ 1 (linStep D):=
    Real.contDiff_exp.smul (contDiff_const.clm_comp ((smooth W 1).clm_comp contDiff_const))
  have dL:=(op.differentiable le_rfl (t r)).hasDerivAt.scomp r dt
  have vary:=dL.clm_apply da
  have fixed:=dL.clm_apply (hasDerivAt_const r (a r))
  have rot (v : V) : W.rotation v=D.rotation v:=by
    rw [W.rotation_eq_cross,D.rotation_eq_cross];change crossProduct (KillingData.generator _).spin v=_
    rw [killingData_spin]
  have other:=(((Real.hasDerivAt_exp (t r)).smul (rotate_time W (t r) (a r))).scomp r dt)
  have h:=fixed.unique other
  simp only [map_zero,add_zero,zero_add,ContinuousLinearMap.smul_apply] at h vary
  change HasDerivAt _ (linStep D (t r) a'+t' • properIncrement D (linStep D (t r) (a r))) r
  apply vary.congr_deriv
  rw [h]
  simp [linStep,properIncrement,rot,W,smul_add,smul_smul,add_comm]

/-- The first derivative of the based, zoomed physical ray through a
moving section. The time velocity is the true field at the restored point. -/
theorem proper_curve_velocity (D : Generator 1) (q o : V) (δ : ℝ) (nd : δ≠0) (cen : D.field q=0)
    {a : ℝ → V} {t : ℝ → ℝ} {r t' : ℝ} {a' : V} (da : HasDerivAt a a' r) (dt : HasDerivAt t t' r) :
    let X:=fun y=>zoomAt o δ (properRay D q (undilate o δ (a y)) (δ*t y))
    HasDerivAt X (Real.exp (δ*t r) • linearPart (sphereRotation 0 D.spin) (δ*t r) a'+
      t' • (D.field o+δ • properIncrement D (X r))) r := by
  let h:=δ*t r
  let L:=linStep D h
  let v:=undilate o δ (a r)-q
  let x:=properRay D q (undilate o δ (a r)) h
  have dd:=((proper_moving_vector D (((da.const_smul δ).const_add o).sub_const q) (dt.const_mul δ)).const_add q).sub_const o
  apply (dd.const_smul δ⁻¹).congr_deriv
  have vx : D.field x=properIncrement D (L v):=by
    rw [proper_center_increment D q x cen];simp [x,properRay,L,linStep,h,v]
  have vel : D.field o+δ • properIncrement D (zoomAt o δ x)=D.field x:=by
    rw [←proper_zoom_velocity];exact congrArg D.field (undilate_zoomAt _ nd _)
  change δ⁻¹ • (L (δ • a')+(δ*t') • properIncrement D (L v))=L a'+t' • (D.field o+δ • properIncrement D (zoomAt o δ x))
  rw [vel,vx,map_smul,smul_add,smul_smul,smul_smul,inv_mul_cancel₀ nd,one_smul,←mul_assoc,inv_mul_cancel₀ nd,one_mul]

/-- At a based zero of the section and time, the proper flow preserves
the section velocity plus orbital drift. Its two acceleration corrections
both carry the zoom times I plus rotation. -/
theorem proper_based_curve_jets (D : Generator 1) (q o : V) (δ : ℝ) (nd : δ≠0) (cen : D.field q=0)
    (a : ℝ → V) (t : ℝ → ℝ) (ab : a 0=0) (tb : t 0=0) (sa : ContDiffAt ℝ 2 a 0) (st : ContDiffAt ℝ 2 t 0) :
    let X:=fun y=>zoomAt o δ (properRay D q (undilate o δ (a y)) (δ*t y))
    let u:=deriv a 0+deriv t 0 • D.field o
    deriv X 0=u ∧ deriv (deriv X) 0=deriv (deriv a) 0+deriv (deriv t) 0 • D.field o+
      deriv t 0 • (δ • properIncrement D (deriv a 0))+deriv t 0 • (δ • properIncrement D u) := by
  let X:=fun y=>zoomAt o δ (properRay D q (undilate o δ (a y)) (δ*t y))
  have xb : X 0=0:=by simp [X,tb,ab,undilate,properRay,rotation_zero,zoomAt]
  have dx {r} (da : DifferentiableAt ℝ a r) (dt : DifferentiableAt ℝ t r) :=
    proper_curve_velocity D q o δ nd cen da.hasDerivAt dt.hasDerivAt
  have first:=dx (sa.differentiableAt (by norm_num)) (st.differentiableAt (by norm_num))
  change HasDerivAt X (linStep D (δ*t 0) (deriv a 0)+_ • (D.field o+δ • properIncrement D (X 0))) 0 at first
  rw [tb,mul_zero,step_zero,xb,map_zero,smul_zero,add_zero] at first
  refine ⟨first.deriv,?_⟩
  have near : deriv X =ᶠ[𝓝 0] fun r=>linStep D (δ*t r) (deriv a r)+deriv t r • (D.field o+δ • properIncrement D (X r)):=by
    filter_upwards [sa.eventually (by norm_num),st.eventually (by norm_num)] with r ha ht
    exact (dx (ha.differentiableAt (by norm_num)) (ht.differentiableAt (by norm_num))).deriv
  have dA:=proper_moving_vector D (Ericksen.Phase.KillingFlow.deriv_at_of_two sa).hasDerivAt ((st.differentiableAt (by norm_num)).hasDerivAt.const_mul δ)
  have dB:=(Ericksen.Phase.KillingFlow.deriv_at_of_two st).hasDerivAt.smul (((((properIncrement D).hasFDerivAt.comp_hasDerivAt 0 first).const_smul δ).const_add (D.field o)))
  have second:=near.deriv_eq.trans (dA.add dB).deriv
  change deriv (deriv X) 0=_
  rw [second]
  simp only [tb,mul_zero,Real.exp_zero,rotation_zero,one_smul,xb,map_zero,smul_zero,add_zero,smul_smul]
  simp only [Function.comp_apply,xb,map_zero,smul_zero,add_zero]
  module

end
end Ericksen.Plane.Dilation
