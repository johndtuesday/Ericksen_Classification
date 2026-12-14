import Ericksen.MarkedCylinderDilation

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Matrix Local Phase Frame Cartesian Compatibility Meridian

/-- The linear part of the signed pose change for the specified source rotation. -/
theorem pose_rotation_linear (g : Motion) (s : Generator 0) (v : V) :
    g.Q.transpose.mulVec (s.rotation v)=crossProduct (cylinderPoseSpin g s) (g.Q.transpose.mulVec v) := by
  let u := g.Q.transpose.mulVec v
  have back : g.Q.mulVec u=v := by rw [show g.Q.mulVec u=(g.Q*g.Q.transpose).mulVec v from mulVec_mulVec ..,mul_eq_one_comm.mp g.orthogonal,one_mulVec]
  have field : s.field (g.act u)=s.rotation v+s.field g.offset := by simp [Motion.act,Generator.field,back,map_add,add_assoc]
  have eq := cylinder_pose_field g s u
  rw [field,mulVec_add] at eq
  exact add_right_cancel eq

/-- For a field centered in the cylinder pose, physical centripetal acceleration
points to the source axis at the same posed height, with factor minus spin squared. -/
theorem centered_cylinder_acceleration (g : Motion) (s : Generator 0) (x : V)
    (center : cylinderCentered (cylinderPoseSpin g s) (cylinderPoseShift g s)) :
    s.rotation (s.field (g.act x))=(-dot s.spin s.spin) • (g.act x-g.act ![0,0,x 2]) := by
  let w := cylinderPoseSpin g s
  let b := cylinderPoseShift g s
  obtain ⟨w₀,w₁,b₀,b₁⟩ := center
  have mag : dot s.spin s.spin=(w 2)^2 := by
    rw [←cylinder_pose_spin_norm g s]
    simp [dot,Fin.sum_univ_three,w₀,w₁,w,pow_two]
  have coord : g.Q.transpose.mulVec (s.rotation (s.field (g.act x))) =
      g.Q.transpose.mulVec ((-dot s.spin s.spin) • (g.act x-g.act ![0,0,x 2])) := by
    rw [pose_rotation_linear,cylinder_pose_field,mag]
    have diff : g.act x-g.act ![0,0,x 2]=g.Q.mulVec (x-![0,0,x 2]) := by rw [Motion.act,Motion.act,mulVec_sub]; abel
    rw [diff,mulVec_smul,mulVec_mulVec,g.orthogonal,one_mulVec]
    ext i; fin_cases i <;> simp [crossProduct,Matrix.vecHead,Matrix.vecTail,w₀,w₁,b₀,b₁,w] <;> ring
  have recover := congrArg g.Q.mulVec coord
  simpa only [mulVec_mulVec,mul_eq_one_comm.mp g.orthogonal,one_mulVec] using recover

/-- On a marked cylinder the actual central radial ray is the Euclidean
dilation ray about the point of the source axis at the marked height. -/
theorem marked_cylinder_radial_ray {d : V} (f : BasedFrame d) (m : MarkedCylinder f.chart)
    (s t : Generator 0) (y : P) (hy : 0<y 0) (inj : Function.Injective d) (ss : s.spin≠0)
    (push : forwardMatch f s t) (r : ℝ) :
    sourceMeridianSlice f s y ![r,y 1]=
      dilationAbout (m.g.act ![0,0,m.o 2]) (r/y 0) f.chart.base.coords := by
  let c := m.g.act ![0,0,m.o 2]
  have ns : dot s.spin s.spin≠0 := fun h => ss (dotProduct_self_eq_zero.mp h)
  have cent := (marked_cylinder_centers_fields m s t (simple_cylinder_nonaffine_parameters f m inj) push).1
  have acc : s.rotation (s.field f.chart.base.coords)=(-dot s.spin s.spin) • (f.chart.base.coords-c) := by
    rw [←m.mark]; exact centered_cylinder_acceleration m.g s _ cent
  have dir (σ) : sourceMeridianDirection s f.chart.base.coords (y 0) σ 0=(y 0)⁻¹ • (f.chart.base.coords-c) := by
    simp only [sourceMeridianDirection,if_pos rfl,map_smul,acc,smul_smul]
    congr 1; field_simp
  simp only [sourceMeridianSlice,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,
    sub_self,zero_smul,add_zero,dir,smul_smul]
  rw [show (r-y 0)*(y 0)⁻¹=r/y 0-1 by field_simp]
  change f.chart.base.coords+(r/y 0-1) • (f.chart.base.coords-c)=c+(r/y 0) • (f.chart.base.coords-c)
  module

/-- A witnessed logarithmic cylinder at a positive simple-spectrum physical
mark satisfies scale agreement in the original material Cartesian coordinates. -/
theorem marked_cylinder_strain_agreement {d : V} (f : BasedFrame d) (m : MarkedCylinder f.chart)
    (s t : Generator 0) (y : P) (hy : 0<y 0) (inj : Function.Injective d) (ss : s.spin≠0)
    (push : forwardMatch f s t) : radialStrainAgreement f s y := by
  let c := m.g.act ![0,0,m.o 2]
  have clock : Tendsto (fun r : ℝ => r/y 0) (𝓝 (y 0)) (𝓝 1) := by
    simpa [hy.ne'] using (continuous_id.div_const (y 0)).tendsto (y 0)
  have lift : Tendsto (fun w : V => f.chart.base.coords+y 0 • w) (𝓝 0) (𝓝 f.chart.base.coords) := by
    simpa using (continuous_const.add (continuous_id.const_smul (y 0))).tendsto (0:V)
  filter_upwards [clock.eventually (cylinder_strain_dilation m (m.o 2))] with r eq
  filter_upwards [lift.eventually eq] with w hw
  rw [marked_cylinder_radial_ray f m s t y hy inj ss push]
  have atOffset : dilationAbout c (r/y 0) (f.chart.base.coords+y 0 • w)=dilationAbout c (r/y 0) f.chart.base.coords+r • w := by
    simp only [dilationAbout,show f.chart.base.coords+y 0 • w-c=(f.chart.base.coords-c)+y 0 • w by abel,
      smul_add,smul_smul,div_mul_cancel₀ _ hy.ne',add_assoc]
  exact (congrArg (pullMetric (placed f.chart)) atOffset.symm).trans hw

/-- A genuine marked logarithmic cylinder has zero normalized radial field.
This certifies all twenty coordinates and permits a singular actual state locus. -/
theorem marked_cylinder_radial_fixed {d : V} (f : BasedFrame d) (m : MarkedCylinder f.chart)
    (s t : Generator 0) (y : P) (hy : 0<y 0) (ss : s.spin≠0) (pure : dot s.spin s.translation=0)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (push : forwardMatch f s t)
    (radius : speedSq s f.chart.base.coords=(y 0)^2*dot s.spin s.spin)
    {H k l : ℝ} (mem : normMark f t (y 0)∈actualLocus d (dot s.spin s.spin) H k l) :
    stateField d (dot s.spin s.spin) 0 (normMark f t (y 0))=0 :=
  radial_fixed_of_constant_jet f s t y hy pos inj push mem (constant_jet_of_radial_strain f s t y hy ss pure
    pos inj push radius (marked_cylinder_strain_agreement f m s t y hy inj ss push))

end
end Ericksen.Plane.CylinderModes
