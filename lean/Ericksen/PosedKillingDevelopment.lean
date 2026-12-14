import Ericksen.CanonicalScrewExclusion
import Ericksen.PhysicalScrewPolarPose
import Ericksen.AngularQuotientFlux
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
open Ericksen.Plane.CylinderModes Ericksen.Plane.Meridian
noncomputable section

/-- A screw of specified angular and axial speeds in canonical Cartesian coordinates. -/
def netCanonicalScrew (b τ : ℝ) : Generator 0:=⟨τ • basisVector 2,(axisRotation b).rotation,(axisRotation b).skew⟩

/-- Canonical Cartesian field, valid also at zero radius and at zero pitch. -/
theorem net_canonical_screw_field (b τ : ℝ) (x : V) :
    (netCanonicalScrew b τ).field x= ![-b*x 1,b*x 0,τ] := by
  ext i;fin_cases i <;> simp [netCanonicalScrew,Generator.field,axisRotation,linear_apply,basisVector,mulVec,dotProduct,Fin.sum_univ_three]

/-- Every spinning Euclidean Killing field has a rigid pose in which its
angular rate is positive and its constant axial speed is its signed pitch. -/
theorem killing_rigid_screw_pose (g : Generator 0) (spin : g.spin≠0) :
    ∃ (m : Motion) (b : ℝ),0<b ∧ ∀ x,g.field (m.act x)=m.Q.mulVec ((netCanonicalScrew b (screwSignedPitch g)).field x) := by
  classical
  obtain ⟨c,h,_,form⟩:=g.killing_forms.2 spin
  have axis : g.rotation (g.field c)=0 := by
    have hc:=form 0
    simp only [add_zero,map_zero] at hc
    rw [hc,g.rotation_eq_cross,map_smul,cross_self,smul_zero]
  obtain ⟨v,off⟩ : ∃ v,foot g.spin v≠0 := by
    by_contra! all
    have zero (v : V) : g.rotation v=0 := by
      have eq : v=height g.spin v • g.spin:=sub_eq_zero.mp (all v)
      conv_lhs => rw [eq,map_smul,g.rotation_eq_cross,cross_self,smul_zero]
    exact spin (by simp [Generator.spin,zero])
  obtain ⟨m⟩:=physical_meridian_exists g c (c+v) spin (by simpa using off)
  refine ⟨screwPolarPose spin axis m,_,(screw_pose_spin spin axis m).1,fun x=>?_⟩
  rw [screw_pose_field spin axis m,net_canonical_screw_field]
  apply congrArg (screwPolarPose spin axis m).Q.mulVec
  ext i;fin_cases i <;> simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul,crossProduct,basisVector]

/-- Rigidly unposing the development preserves all measured tangent
pairings and conjugates its vertical Killing generator on the whole cover. -/
theorem killing_development_unpose (G : V → V) (m : Motion) (g k : Generator 0)
    (an : ∀ z,AnalyticAt ℝ G z) (field : ∀ x,g.field (m.act x)=m.Q.mulVec (k.field x))
    (vert : ∀ z,fderiv ℝ G z (basisVector 2)=g.field (G z)) :
    let A:=m.undo ∘ G
    (∀ z,AnalyticAt ℝ A z) ∧ (∀ z,fderiv ℝ A z (basisVector 2)=k.field (A z)) ∧
    ∀ z u v,Tilt.derivativeMetric A z u v=Tilt.derivativeMetric G z u v := by
  intro A
  have der z u : fderiv ℝ A z u=m.Q.transpose.mulVec (fderiv ℝ G z u) := by
    rw [show fderiv ℝ A z=_ from ((m.undo_deriv _).comp z (an z).differentiableAt.hasFDerivAt).fderiv]
    exact linear_apply _ _
  refine ⟨fun z=>?_,fun z=>?_,fun z u v=>?_⟩
  · change AnalyticAt ℝ (fun y=>m.Q.transpose.mulVec (G y-m.offset)) z
    simp_rw [←linear_apply]
    exact ((linear m.Q.transpose).analyticAt _).comp ((an z).sub analyticAt_const)
  · have f:=field (m.undo (G z))
    rw [m.act_undo] at f
    rw [der,vert,f,mulVec_mulVec,m.orthogonal,one_mulVec];rfl
  · unfold Tilt.derivativeMetric
    rw [der,der]
    change _ ⬝ᵥ _=_ ⬝ᵥ _
    rw [dotProduct_mulVec,←mulVec_transpose,transpose_transpose,mulVec_mulVec,mul_eq_one_comm.mpr m.orthogonal,one_mulVec]

/-- A spinning global Killing development with uniformly positive ratios
has zero signed pitch in its own Euclidean frame. No pose is an input. -/
theorem spinning_cover_pitch_zero (S : ℝ × ℝ → Vec 6 × V) (w : V) (G : V → V) (g : Generator 0)
    (spin : g.spin≠0) (positive : ∀ p i,0<(S p).2 i) (weights : ∀ i,0<w i) {ε : ℝ} (he : 0<ε)
    (ratio : ∀ p i j,ε≤(S p).2 i/(S p).2 j) (an : ∀ z,AnalyticAt ℝ G z)
    (met : ∀ z u v,Tilt.derivativeMetric G z u v=principalCoverMetric S 0 w z u v)
    (vert : ∀ z,fderiv ℝ G z (basisVector 2)=g.field (G z)) : screwSignedPitch g=0 := by
  by_contra nonzero
  obtain ⟨m,b,pb,pose⟩:=killing_rigid_screw_pose g spin
  obtain ⟨a,v,h⟩:=killing_development_unpose G m g _ an pose vert
  exact canonical_screw_impossible S w _ _ positive weights he ratio a (fun z u k=>(h z u k).trans (met z u k))
    v pb.ne' nonzero (net_canonical_screw_field b _)
end
end Ericksen.OneTwist
