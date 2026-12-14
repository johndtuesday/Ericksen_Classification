import Ericksen.CylindricalOrbitPose

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Phase.KillingFlow Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- Positive-radius cylindrical coordinates are smooth in the actual fixed
pose. The angular and axial derivatives along each of the three geometric
columns are measured on one neighborhood of the mark. -/
theorem cylindrical_orbit_labels {Z C z : V} (unit : dot Z Z=1) (live : cylinderTurn Z C z≠0) :
    ∃ (g : Motion) (L : V→V) (r : ℝ), 0<r ∧ g.Q.det=1 ∧ g.Q.mulVec (basisVector 2)=Z ∧
      cylinderTurn Z C g.offset=0 ∧ L z=![r,0,0] ∧ ContDiffAt ℝ ∞ L z ∧ ∀ᶠ y in 𝓝 z,
      let W:=cylinderTurn Z C y
      0<L y 0 ∧ g.act (F3.source (L y))=y ∧ dot W W=(L y 0)^2 ∧
      fderiv ℝ L y W=basisVector 1 ∧ fderiv ℝ L y Z=basisVector 2 ∧
      fderiv ℝ L y (crossProduct W Z)=(L y 0) • basisVector 0 := by
  obtain ⟨g,r,pr,det,axis,center,mark⟩:=marked_cylindrical_pose unit live
  let q:V:=![r,0,0];let X:=g.act ∘ F3.source
  have base : X q=z:=mark
  have sc : ContDiff ℝ ∞ F3.source := by
    apply contDiff_pi.mpr
    let p (i : Fin 3):=(ContinuousLinearMap.proj i : V →L[ℝ] ℝ)
    intro i;fin_cases i
    · exact (p 0).contDiff.mul (p 1).contDiff.cos
    · exact (p 0).contDiff.mul (p 1).contDiff.sin
    · exact (p 2).contDiff
  have sg : ContDiff ℝ ∞ g.act := by simpa only [Motion.act,←Cartesian.linear_apply] using (Cartesian.linear g.Q).contDiff.add (contDiff_const (c:=g.offset))
  have sx : ContDiff ℝ ∞ X:=sg.comp sc
  have jx : (jac X q).det=r := by
    rw [show jac X q= g.Q*jac F3.source q from (jac_comp _ _ _ (g.act_deriv _).differentiableAt (sc.differentiable (by decide) q)).trans (by rw [g.jac_act]),
      F3.source_jac,det_mul,det_mul,det,F3.rotation_det,one_mul,one_mul]
    simp [F3.scaleColumns,det_fin_three,q]
  obtain ⟨e,he,mem,se⟩:=marked_reading_inverse sx.contDiffAt (jx.symm ▸ pr.ne')
  let L : V→V:=e.symm
  have eq : e q=z := (congrFun he q).trans base
  have lz : L z=q:=eq ▸ e.left_inv mem
  have sl : ContDiffAt ℝ ∞ L z:=base ▸ se
  have tz : z∈e.target:=eq ▸ e.map_source mem
  have pp : ∀ᶠ y in 𝓝 z,0<L y 0 := continuousAt_const.eventually_lt (contDiffAt_pi.mp sl 0).continuousAt (by rw [lz];exact pr)
  refine ⟨g,L,r,pr,det,axis,center,lz,sl,?_⟩
  filter_upwards [pp,e.open_target.mem_nhds tz,(sl.of_le (show (1:WithTop ℕ∞)≤∞ by decide)).eventually (by decide)] with y pos hy reg
  have back : e (L y)=y:=e.right_inv hy
  have xy : X (L y)=y:=(congrFun he _).symm.trans back
  have ec (v : V) : fderiv ℝ L y (fderiv ℝ X (L y) v)=v:=by
    have h:=marked_derivative_cancel e (e.map_target hy)
      (show DifferentiableAt ℝ (e : V→V) (L y) from he.symm ▸ sx.differentiable (by decide) _)
      (show DifferentiableAt ℝ L (e (L y)) from back.symm ▸ reg.differentiableAt (by decide)) v
    change fderiv ℝ L (e (L y)) (fderiv ℝ (e : V→V) (L y) v)=v at h
    rwa [back,he] at h
  have col:=posed_cylindrical_columns g det axis center (L y)
  change fderiv ℝ X (L y) (basisVector 1)=cylinderTurn Z C (X (L y)) ∧
    fderiv ℝ X (L y) (basisVector 2)=Z ∧
    crossProduct (cylinderTurn Z C (X (L y))) Z=(L y 0) • fderiv ℝ X (L y) (basisVector 0) ∧ _ at col
  obtain ⟨ang,ax,rad,len⟩:=col
  rw [xy] at ang rad
  refine ⟨pos,xy,?_,by rw [←ang,ec],by rw [←ax,ec],by rw [rad,map_smul,ec]⟩
  change dot (cylinderTurn Z C (X (L y))) (cylinderTurn Z C (X (L y)))=_ at len
  simpa only [xy] using len
end
end Ericksen.Variable
