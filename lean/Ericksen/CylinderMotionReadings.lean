import Ericksen.CylinderSlopeSpectrum

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian Meridian

/-- Spin in the coordinates of a rigid pose, including its orientation sign. -/
def cylinderPoseSpin (g : Motion) (s : Generator 0) : V :=
  signedRulerVolume g.Q.transpose • g.Q.transpose.mulVec s.spin

/-- Constant part of the field about the origin of the specified pose. -/
def cylinderPoseShift (g : Motion) (s : Generator 0) : V :=
  g.Q.transpose.mulVec (s.field g.offset)

private theorem pose_unit (g : Motion) : gram g.Q.transpose (fun _ => 1) := by
  intro i j
  simpa only [mul_apply,transpose_apply,one_apply] using congrFun (congrFun g.orthogonal i) j

/-- The signed pose spin has the squared speed of the original rotation. -/
theorem cylinder_pose_spin_norm (g : Motion) (s : Generator 0) :
    dot (cylinderPoseSpin g s) (cylinderPoseSpin g s)=dot s.spin s.spin := by
  let Q := g.Q.transpose
  have orth : Q.transpose*Q=1 := by simpa [Q] using mul_eq_one_comm.mp g.orthogonal
  have iso : dotProduct (Q.mulVec s.spin) (Q.mulVec s.spin)=dot s.spin s.spin := by
    rw [dotProduct_mulVec,←mulVec_transpose,mulVec_mulVec,orth,one_mulVec]; rfl
  change dotProduct (_ • Q.mulVec s.spin) (_ • Q.mulVec s.spin)=_
  simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul,←mul_assoc,←sq,iso]
  rw [signed_ruler_volume_sq _ (pose_unit _),one_mul]

/-- In a rigid cylinder pose the specified field has the original affine
Killing form with the signed spin and the shifted constant just defined. -/
theorem cylinder_pose_field (g : Motion) (s : Generator 0) (x : V) :
    g.Q.transpose.mulVec (s.field (g.act x)) =
      crossProduct (cylinderPoseSpin g s) x + cylinderPoseShift g s := by
  let Q := g.Q.transpose
  let σ := signedRulerVolume Q
  have cross := ruler_cross_coordinates Q (pose_unit g) s.spin (g.Q.mulVec x)
  rw [mulVec_mulVec,g.orthogonal,one_mulVec] at cross
  have unit : σ*σ=1 := by simpa only [pow_two] using signed_ruler_volume_sq Q (pose_unit g)
  have rot : crossProduct (cylinderPoseSpin g s) x=Q.mulVec (s.rotation (g.Q.mulVec x)) := by
    change crossProduct (σ • Q.mulVec s.spin) x=_
    rw [map_smul,LinearMap.smul_apply,cross,←s.rotation_eq_cross,smul_smul,unit,one_smul]
  rw [rot]
  simp [Generator.field,Motion.act,cylinderPoseShift,Q,mulVec_add,add_assoc]

/-- Cylindrical unit-frame components of a Killing field written in the pose. -/
def cylinderFieldReading (w v : V) (r θ z : ℝ) : V :=
  (F3.rotation θ).transpose.mulVec (crossProduct w (cyl r θ z) + v)

/-- Differential matching yields a single three-component velocity
identity on the regular open parameter germ, in the two independent poses. -/
theorem marked_cylinder_velocity_readings {c : Chart} (m : MarkedCylinder c) (s t : Generator 0)
    (push : ∀ᶠ x in 𝓝 c.base.coords, fderiv ℝ (placed c) x (s.field x)=t.field (placed c x)) :
    ∀ᶠ q in 𝓝 m.o, let θ := m.M*q 1+m.K*Real.log (q 0)-m.K*Real.log m.R
      (logShearBlock m.A m.M m.K m.E).mulVec
        (cylinderFieldReading (cylinderPoseSpin m.g s) (cylinderPoseShift m.g s) (q 0) (q 1) (q 2)) =
        cylinderFieldReading (cylinderPoseSpin m.h t) (cylinderPoseShift m.h t) (m.A*q 0) θ (m.E*q 2) := by
  let src := m.g.act ∘ F3.source
  have tend : Tendsto src (𝓝 m.o) (𝓝 c.base.coords) := by
    have ct : ContinuousAt src m.o := (m.g.act_deriv _).continuousAt.comp (F3.source_smooth _).continuousAt
    exact m.mark ▸ ct.tendsto
  have pos : ∀ᶠ q : V in 𝓝 m.o, 0 < q 0 := (continuous_apply (0:Fin 3)).continuousAt.eventually (lt_mem_nhds m.regular)
  filter_upwards [marked_cylinder_gradient m,tend.eventually push,m.row,pos] with q grad matchv row hq
  let θ := m.M*q 1+m.K*Real.log (q 0)-m.K*Real.log m.R
  let S := posedPolarFrame m.g (q 1)
  let T := posedPolarFrame m.h θ
  let L := logShearBlock m.A m.M m.K m.E
  have row' : placed c (src q)=m.h.act (cyl (m.A*q 0) θ (m.E*q 2)) := by
    change placed c (m.g.act (cyl _ _ _))=_
    rw [row]; dsimp [θ]; rw [Real.log_div hq.ne' m.radius.ne',mul_sub,add_sub_assoc]
  rw [←mat_action,show jac (placed c) (src q)=T*L*S.transpose from grad,row'] at matchv
  have reduced := congrArg T.transpose.mulVec matchv
  simp only [mulVec_mulVec,←Matrix.mul_assoc,show T.transpose*T=1 from posed_polar_frame_orthogonal _ _,one_mul] at reduced
  change L.mulVec _=_
  simpa only [T,S,posedPolarFrame,transpose_mul,←mulVec_mulVec,src,Function.comp_apply,F3.source,
    cylinder_pose_field,cylinderFieldReading] using reduced

end
end Ericksen.Plane
