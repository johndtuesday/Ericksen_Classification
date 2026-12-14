import Ericksen.HelicityTransportJet
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Matrix
open scoped ContDiff
local notation "D" => Fin 2 → ℝ

/-- Smooth planar transport with positive weight and singular linearization.
The scalar is nonzero in every neighborhood, and fails analyticity at the
mark. This example concerns the scalar index argument in isolation. -/
theorem smooth_helicity_boundary :
    let X:=fun z : D=>![z 0^2,-z 1]
    let H:=fun z : D=>expNegInvGlue (z 0)
    let L:Matrix (Fin 2) (Fin 2) ℝ:=!![0,0;0,-1]
    ContDiff ℝ ∞ H ∧ X 0=0 ∧ fderiv ℝ X 0=L.mulVecLin.toContinuousLinearMap ∧
      L.trace= -1 ∧ L.det=0 ∧ (∀ z,fderiv ℝ H z (X z)=H z) ∧
      (¬ (∀ᶠ z in 𝓝 0,H z=0)) ∧ ¬ AnalyticAt ℝ H 0 := by
  intro X H L
  let v (i : Fin 2) : D →L[ℝ] ℝ:=ContinuousLinearMap.proj i
  have smooth : ContDiff ℝ ∞ H:=expNegInvGlue.contDiff.comp (v 0).contDiff
  have ax : AnalyticAt ℝ X 0:=by
    apply analyticAt_pi_iff.mpr;intro i;fin_cases i
    · exact ((v 0).analyticAt 0).pow 2
    · exact ((v 1).analyticAt 0).neg
  have zero:X 0=0:=by ext i;fin_cases i <;> simp [X]
  have dx : HasFDerivAt X L.mulVecLin.toContinuousLinearMap 0:=by
    apply hasFDerivAt_pi'.mpr;intro i;fin_cases i
    · convert ((v 0).hasFDerivAt (x:=0)).mul ((v 0).hasFDerivAt (x:=0)) using 1
      · funext z;change z 0^2=z 0*z 0;ring
      · ext w;simp [L,v,mulVec,dotProduct,Fin.sum_univ_two,ContinuousLinearMap.comp_apply]
    · convert ((v 1).hasFDerivAt (x:=0)).neg using 1
      ext w;simp [L,v,mulVec,dotProduct,Fin.sum_univ_two,ContinuousLinearMap.comp_apply]
  have tr:L.trace= -1:=by norm_num [L,trace,Fin.sum_univ_two]
  have det:L.det=0:=by norm_num [L,det_fin_two]
  have transport (z : D) : fderiv ℝ H z (X z)=H z:=by
    have derivative : HasDerivAt expNegInvGlue ((z 0)⁻¹^2*expNegInvGlue (z 0)) (z 0):=by
      simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 (z 0)
    rw [show fderiv ℝ H z=_ from (derivative.comp_hasFDerivAt_of_eq (h₂:=expNegInvGlue) z (v 0).hasFDerivAt rfl).fderiv]
    change ((z 0)⁻¹^2*expNegInvGlue (z 0))*(z 0)^2=expNegInvGlue (z 0)
    by_cases nz:z 0=0
    · simp [nz]
    · field_simp
  have live : ¬ (∀ᶠ z in 𝓝 0,H z=0):=by
    intro flat
    obtain ⟨r,pos,ball⟩:=Metric.mem_nhds_iff.mp flat
    let z:D:=![r/2,0]
    have inside : z∈Metric.ball 0 r:=by
      rw [Metric.mem_ball,dist_zero_right,pi_norm_lt_iff pos]
      intro i;fin_cases i <;> simp [z,abs_of_pos pos,pos]
    have hz:H z≠0:=(expNegInvGlue.pos_of_pos (show 0<z 0 from half_pos pos)).ne'
    exact hz (ball inside)
  refine ⟨smooth,zero,dx.fderiv,tr,det,transport,live,fun ana=>?_⟩
  have bad:=analytic_helicity_saddle (b:=fun _=>1) L dx.fderiv ax zero ana live (differentiableAt_const _)
    (by linarith only [tr]) zero_lt_one (Eventually.of_forall fun z=>by simpa using transport z)
  linarith only [bad,det]

end
end Ericksen.Plane.Dilation
