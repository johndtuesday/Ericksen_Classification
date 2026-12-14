import Ericksen.DevelopedPoleSpiralTangent

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- A pose taking its entire axial line to the physical missing line has zero
horizontal offset and a block diagonal orthogonal part, including reversed height. -/
theorem pole_axis_pose_entries (g : Motion)
    (axis : Set.range (fun s=>g.act (cyl 0 0 s))={y : V | y 0=0 ∧ y 1=0}) :
    g.offset 0=0 ∧ g.offset 1=0 ∧ g.Q 0 2=0 ∧ g.Q 1 2=0 ∧ g.Q 2 0=0 ∧ g.Q 2 1=0 ∧ g.Q 2 2^2=1 := by
  have inc (s : ℝ) : g.act (cyl 0 0 s) 0=0 ∧ g.act (cyl 0 0 s) 1=0:=by
    change g.act (cyl 0 0 s)∈{y : V | y 0=0 ∧ y 1=0};rw [←axis];exact mem_range_self s
  have z:=inc 0;have u:=inc 1
  simp [Motion.act,cyl,mulVec,dotProduct,Fin.sum_univ_three] at z u
  rw [z.1,z.2,add_zero,add_zero] at u
  have en := congrArg (fun M : Mat=>M 2 2) g.orthogonal
  have v (j : Fin 3) (hj : j≠2) :=congrArg (fun M : Mat=>M j 2) g.orthogonal
  simp [Matrix.mul_apply,Fin.sum_univ_three,u.1,u.2,one_apply] at en
  have nz : g.Q 2 2≠0:=by intro eq;rw [eq] at en;norm_num at en
  have left:=v 0 (by decide);have right:=v 1 (by decide)
  simp [Matrix.mul_apply,Fin.sum_univ_three,u.1,u.2,one_apply,nz] at left right
  exact ⟨z.1,z.2,u.1,u.2,left,right,by linarith only [en]⟩

/-- Distance from the physical missing line equals the model's cylindrical radius
at every point, for either orientation and every axial offset. -/
theorem pole_axis_radius (g : Motion)
    (axis : Set.range (fun s=>g.act (cyl 0 0 s))={y : V | y 0=0 ∧ y 1=0}) (x : V) :
    radiusSq (g.act x)=radiusSq x := by
  obtain ⟨p,q,u,v,b,c,_⟩:=pole_axis_pose_entries g axis
  have i:=congrArg (fun M : Mat=>M 0 0) g.orthogonal
  have j:=congrArg (fun M : Mat=>M 1 1) g.orthogonal
  have k:=congrArg (fun M : Mat=>M 0 1) g.orthogonal
  simp [Matrix.mul_apply,Fin.sum_univ_three,b,c,one_apply] at i j k
  simp [radiusSq,Motion.act,mulVec,dotProduct,Fin.sum_univ_three,p,q,u,v]
  linear_combination (x 0)^2*i+(x 1)^2*j+2*x 0*x 1*k

/-- The shifted target pose returns from the marked tangent's Cartesian origin to the original physical coordinates. -/
def poleCenteredPose (g : Motion) (x : V) : Motion := {g with offset:=g.offset+tubeLogPosition x}

/-- The log-radius of an unposed lifted point is its actual physical log-radius. -/
theorem pole_axis_undo_radius (g : Motion)
    (axis : Set.range (fun s=>g.act (cyl 0 0 s))={y : V | y 0=0 ∧ y 1=0}) (x : V) :
    radiusSq (g.undo (tubeLogPosition x))=Real.exp (x 0)^2 := by
  rw [←pole_axis_radius g axis,g.act_undo];exact BlockStress.radius_cyl ..

end
end Ericksen.Plane.Dilation
