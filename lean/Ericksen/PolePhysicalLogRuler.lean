import Ericksen.SpiralLogMetricSpectrum

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

open Meridian

/-- The sign of the angular coordinate in the plane perpendicular to the physical axis. -/
def polePlanarSign (g : Motion) : ℝ := g.Q 0 0*g.Q 1 1-g.Q 0 1*g.Q 1 0

/-- The constant change of polar-frame orientation from the classified pose to the physical ruler. -/
def poleOrientation (g : Motion) : Mat := diagonal ![1,polePlanarSign g,g.Q 2 2]

/-- The horizontal determinant of an axis-preserving orthogonal pose is a sign. -/
theorem pole_planar_sign_square (g : Motion)
    (axis : Set.range (fun s=>g.act (cyl 0 0 s))={y : V | y 0=0 ∧ y 1=0}) : polePlanarSign g^2=1 := by
  obtain ⟨_,_,_,_,a,b,_⟩:=pole_axis_pose_entries g axis
  have i:=congrArg (fun M : Mat=>M 0 0) g.orthogonal
  have j:=congrArg (fun M : Mat=>M 1 1) g.orthogonal
  have k:=congrArg (fun M : Mat=>M 0 1) g.orthogonal
  simp [Matrix.mul_apply,Fin.sum_univ_three,a,b,one_apply] at i j k
  unfold polePlanarSign
  linear_combination (g.Q 0 1^2+g.Q 1 1^2)*i+j-(g.Q 0 0*g.Q 0 1+g.Q 1 0*g.Q 1 1)*k

/-- In the original log-cylinder coordinates the only difference between the
moving frames is the fixed angular and axial signs. -/
theorem pole_physical_frame (g : Motion)
    (axis : Set.range (fun s=>g.act (cyl 0 0 s))={y : V | y 0=0 ∧ y 1=0}) (x : V) :
    poleCoverAxes g x=F3.rotation (x 1)*poleOrientation g := by
  obtain ⟨p,q,u,v,b,c,_⟩:=pole_axis_pose_entries g axis
  have row:=mul_eq_one_comm.mp g.orthogonal
  have i:=congrArg (fun M : Mat=>M 0 0) row;have j:=congrArg (fun M : Mat=>M 1 1) row
  have k:=congrArg (fun M : Mat=>M 0 1) row
  simp [Matrix.mul_apply,Fin.sum_univ_three,u,v,one_apply] at i j k
  let co:=Real.cos (x 1);let si:=Real.sin (x 1)
  have z0 : g.undo (tubeLogPosition x) 0/Real.exp (x 0)=g.Q 0 0*co+g.Q 1 0*si:=by
    simp [Motion.undo,tubeLogPosition,cyl,mulVec,dotProduct,Fin.sum_univ_three,p,q,b,co,si];field_simp;ring
  have z1 : g.undo (tubeLogPosition x) 1/Real.exp (x 0)=g.Q 0 1*co+g.Q 1 1*si:=by
    simp [Motion.undo,tubeLogPosition,cyl,mulVec,dotProduct,Fin.sum_univ_three,p,q,c,co,si];field_simp;ring
  unfold poleCoverAxes;dsimp only;rw [z0,z1]
  ext s t;fin_cases s <;> fin_cases t <;> simp [poleOrientation,polePlanarSign,F3.rotation,Matrix.mul_apply,Fin.sum_univ_three,Matrix.diagonal,u,v,b,c,co,si,Matrix.cons_val_two] <;>
    first | ring1 | linear_combination Real.cos (x 1)*i+Real.sin (x 1)*k | linear_combination Real.cos (x 1)*k+Real.sin (x 1)*j

/-- The Cartesian log-cylinder itself, in the original axes. -/
def polePhysicalPose : Motion := ⟨1,by simp,0⟩

/-- The horizontal covariant metric in the original angular orientation. -/
theorem pole_physical_log_block (g : Motion)
    (axis : Set.range (fun s=>g.act (cyl 0 0 s))={y : V | y 0=0 ∧ y 1=0}) (M : Mat) (x : V) :
    poleHorizontalMetric polePhysicalPose (poleCoverTensor g M x) x=
      Real.exp (2*x 0) • (fun i j : Fin 2=>(BlockStress.conjugate (poleOrientation g) M) i.castSucc j.castSucc : Matrix (Fin 2) (Fin 2) ℝ) := by
  have eq : poleCoverTensor g M x=BlockStress.conjugate (posedPolarFrame polePhysicalPose (x 1)) (BlockStress.conjugate (poleOrientation g) M):=by
    simp [poleCoverTensor,pole_physical_frame g axis,posedPolarFrame,polePhysicalPose,BlockStress.conjugate,transpose_mul,Matrix.mul_assoc]
  rw [eq,pole_log_metric_block]

end
end Ericksen.Plane.Dilation
