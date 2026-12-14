import Ericksen.DirectorFrameReadings
namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Repeated
noncomputable section

/-- The Cartesian pullback connection correction is the ambient second
derivative brought back through the inverse tangent map. -/
def placementCorrection (X : V → V) (z u v : V) : V :=
  (jac X z)⁻¹.mulVec (fderiv ℝ (fderiv ℝ X) z u v)

/-- Invertibility of the actual placement gradient recovers the Hessian
from the comparison tensor in every pair of directions. -/
theorem develop_placement_correction {X : V → V} {z : V} (det : (jac X z).det≠0) (u v : V) :
    fderiv ℝ X z (placementCorrection X z u v)=fderiv ℝ (fderiv ℝ X) z u v := by
  rw [←mat_action,placementCorrection,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr det),one_mulVec]

/-- For two actual smooth vector fields, the Euclidean derivative of the
pushed vector, pulled back to the material point, equals the ordinary
Cartesian derivative plus the bilinear connection correction. -/
theorem placement_connection_difference {X Vfield : V → V} {z : V} (sx : ContDiffAt ℝ 2 X z)
    (sv : DifferentiableAt ℝ Vfield z) (det : (jac X z).det≠0) (u : V) :
    (jac X z)⁻¹.mulVec (fderiv ℝ (fun y=>fderiv ℝ X y (Vfield y)) z u)=
      fderiv ℝ Vfield z u+placementCorrection X z u (Vfield z) := by
  have der := ((sx.fderiv_right (m:=1) (by decide)).differentiableAt (by decide)).hasFDerivAt.clm_apply sv.hasFDerivAt
  rw [der.fderiv]
  change (jac X z)⁻¹.mulVec (fderiv ℝ X z (fderiv ℝ Vfield z u)+fderiv ℝ (fderiv ℝ X) z u (Vfield z))=_
  rw [Matrix.mulVec_add,←mat_action,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr det),Matrix.one_mulVec]
  rfl

/-- Appendix A's Cartesian Christoffel formula for an actual immersion of
full rank, including the inverse of the measured metric. The components of
the correction are evaluated on the two specified Cartesian basis vectors. -/
theorem cartesian_metric_difference {X : V → V} {z : V} (sx : ContDiffAt ℝ 2 X z)
    (det : (jac X z).det≠0) (i j : Fin 3) :
    let C : Mat := (jac X z).transpose * jac X z
    let r : V := fun k=>pd i (metricEntry X j k) z+pd j (metricEntry X i k) z-pd k (metricEntry X i j) z
    placementCorrection X z (basisVector i) (basisVector j)=(1/2 : ℝ) • C⁻¹.mulVec r := by
  intro C r
  let H := fderiv ℝ (fderiv ℝ X) z (basisVector i) (basisVector j)
  let v := placementCorrection X z (basisVector i) (basisVector j)
  have der : pd i (pd j X) z=H := by
    unfold pd;rw [fderiv_clm_apply ((sx.fderiv_right (m:=1) (by decide)).differentiableAt (by decide)) (differentiableAt_const _)]
    simp [H]
  have Jv : (jac X z).mulVec v=H := (mat_action _ _ _).trans (develop_placement_correction det _ _)
  have gram : C.mulVec v=(1/2 : ℝ) • r := by
    change ((jac X z).transpose * jac X z).mulVec v=_
    rw [←Matrix.mulVec_mulVec,Jv]
    ext k
    change dot (pd k X z) H=(1/2 : ℝ)*r k
    have e:=normal_first_kind sx i j k
    rw [der,show dot H (pd k X z)=dot (pd k X z) H by simp only [dot,mul_comm]] at e
    change 2*dot (pd k X z) H=r k at e; rw [←e]; ring
  have pos : IsUnit C.det := isUnit_iff_ne_zero.mpr (by
    change ((jac X z).transpose * jac X z).det≠0;rw [det_mul,det_transpose];exact mul_ne_zero det det)
  have e:=congrArg C⁻¹.mulVec gram
  rwa [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ pos,Matrix.one_mulVec,Matrix.mulVec_smul] at e
end
end Ericksen.Variable
