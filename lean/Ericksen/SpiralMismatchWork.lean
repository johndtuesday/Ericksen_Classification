import Ericksen.SpiralPressurePeriods

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Meridian Matrix MeasureTheory

/-- The unit-rate physical azimuthal vector has length equal to the distance from the axis. -/
def cylinderAzimuth (x : V) : V := ![-x 1,x 0,0]

/-- A centered dilation combined with an axial spin, in the rotating cylindrical frame. -/
theorem cylinder_spinning_vector (r t z h : ℝ) :
    (F3.rotation t).mulVec (![r,h*r,z] : V)=cyl r t z+h • cylinderAzimuth (cyl r t z) := by
  ext i;fin_cases i <;> simp [F3.rotation,cyl,cylinderAzimuth,mulVec,dotProduct,Fin.sum_univ_three,
    Matrix.cons_val_two,Pi.smul_apply,smul_eq_mul] <;> ring

/-- Incompressibility in the manuscript corresponds to the scalar condition a²b=1. -/
theorem spiral_cylinder_det (a b s d : ℝ) (x : V) (hx : 0<radiusSq x) :
    (chartJac (spiralCylinder a b s d) x).det=a^2*b := by
  obtain ⟨q,hr,rfl⟩:=positive_cylinder_rep x hx
  rw [chartJac_eq (spiral_cylinder_analytic _ _ _ _ _ hx).differentiableAt,spiral_cylinder_gradient _ _ _ _ q hr]
  simp only [det_mul,det_transpose,F3.rotation_det,one_mul,mul_one]
  simp [logShearBlock,det_fin_three,pow_two,mul_assoc]

/-- At every nonaxial point the physical derivative intertwines spin rates h and h+s
of the two centered, unit-rate similarities. -/
theorem spiral_generator_match (a b s d h : ℝ) (x : V) (hx : 0<radiusSq x) :
    let F:=spiralCylinder a b s d
    fderiv ℝ F x (x+h • cylinderAzimuth x)=F x+(h+s) • cylinderAzimuth (F x) := by
  intro F;obtain ⟨q,hr,rfl⟩:=positive_cylinder_rep x hx
  let t:=q 1+s*Real.log (q 0)+d
  have block : (logShearBlock a 1 s b).mulVec ![q 0,h*q 0,q 2]=(![a*q 0,(h+s)*(a*q 0),b*q 2] : V):=by
    ext i;fin_cases i <;> simp [logShearBlock,mulVec,dotProduct,Fin.sum_univ_three,Matrix.cons_val_two] <;> ring
  have read : F (F3.source q)=cyl (a*q 0) t (b*q 2):=spiral_cylinder_polar a b s d _ _ _ hr
  rw [←mat_action,show jac F (F3.source q)=_ from spiral_cylinder_gradient a b s d q hr,read]
  rw [F3.source,←cylinder_spinning_vector,mulVec_mulVec,Matrix.mul_assoc (_*_) (F3.rotation (q 1)).transpose,F3.rotation_transpose_mul,mul_one,
    ←mulVec_mulVec,block,cylinder_spinning_vector]

/-- The physical angular vector itself is matched without any shift, for every radius. -/
theorem spiral_azimuth_push (a b s d : ℝ) (x : V) (hx : 0<radiusSq x) :
    let F:=spiralCylinder a b s d
    fderiv ℝ F x (cylinderAzimuth x)=cylinderAzimuth (F x) := by
  intro F
  have u:=spiral_generator_match a b s d 0 x hx;have v:=spiral_generator_match a b s d 1 x hx
  change fderiv ℝ F x (x+0 • _) = F x+(0+s) • _ at u
  change fderiv ℝ F x (x+1 • _) = F x+(1+s) • _ at v
  simp only [zero_smul,add_zero,zero_add] at u
  simp only [one_smul,map_add,u,add_smul] at v
  rw [add_assoc] at v
  have h : s • cylinderAzimuth (F x)+fderiv ℝ F x (cylinderAzimuth x)=cylinderAzimuth (F x)+s • cylinderAzimuth (F x):=add_left_cancel v
  rw [add_comm (cylinderAzimuth (F x))] at h
  exact add_left_cancel h

/-- In the isochoric cylinder the actual Euler mismatch is s times the azimuthal vector,
and its push is s times the target azimuthal vector. -/
theorem spiral_euler_mismatch (a b s d : ℝ) (vol : a^2*b=1) (x : V) (hx : 0<radiusSq x) :
    let F:=spiralCylinder a b s d;let Z:=eulerMismatchField F 0 0 x
    Z=s • cylinderAzimuth x ∧ fderiv ℝ F x Z=s • cylinderAzimuth (F x) := by
  intro F Z
  have df:=(spiral_cylinder_analytic a b s d x hx).differentiableAt
  have unit : (chartJac F x).det=1:=(spiral_cylinder_det a b s d x hx).trans vol
  have inj:=Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det (chartJac F x)).mpr (unit.symm ▸ isUnit_one))
  have dZ:=euler_mismatch_push F 0 0 x df unit
  have radial:=spiral_generator_match a b s d 0 x hx
  change fderiv ℝ F x (x+0 • _)=F x+(0+s) • _ at radial
  simp only [zero_smul,add_zero,zero_add] at radial
  change fderiv ℝ F x Z=_ at dZ
  simp only [sub_zero,radial,add_sub_cancel_left] at dZ
  refine ⟨inj ?_,dZ⟩
  rw [chartJac_eq df,mat_action,mat_action,map_smul,show fderiv ℝ F x (cylinderAzimuth x)=_ from spiral_azimuth_push a b s d x hx,dZ]

/-- The force on Z is a constant, and the squared pushed mismatch has the stated r² factor. -/
theorem spiral_pointwise_work (a b s d : ℝ) (vol : a^2*b=1) (r t z : ℝ) (hr : 0<r) :
    let F:=spiralCylinder a b s d;let x:=cyl r t z;let Z:=eulerMismatchField F 0 0 x
    dot (divergence (pullMetric F) x) Z=2*a^2*s^2 ∧
    dot (fderiv ℝ F x Z) (fderiv ℝ F x Z)=a^2*s^2*r^2 ∧ dot x Z=0 := by
  intro F x Z
  have hx : 0<radiusSq x:=(BlockStress.radius_cyl ..) ▸ sq_pos_of_pos hr
  have ⟨src,tgt⟩:=spiral_euler_mismatch a b s d vol x hx
  change Z=_ at src;change fderiv ℝ F x Z=_ at tgt
  have aa : dot (divergence (pullMetric F) x) (cylinderAzimuth x)=2*a^2*s:=spiral_cylinder_angular_work a b s d x hx
  have norm (y : V) : dot (cylinderAzimuth y) (cylinderAzimuth y)=radiusSq y:=by
    simp [dot,cylinderAzimuth,radiusSq,Fin.sum_univ_three,Matrix.cons_val_two];ring
  refine ⟨?_,?_,?_⟩
  · rw [src];change dotProduct _ (s • _) = _;rw [dotProduct_smul];change s*dot _ _=_;rw [aa];ring
  · rw [tgt];change dotProduct (s • _) (s • _) = _;rw [smul_dotProduct,dotProduct_smul]
    change s*(s*dot _ _)=_
    rw [norm];change s*(s*radiusSq (spiralCylinder a b s d (cyl r t z)))=_
    rw [spiral_cylinder_polar _ _ _ _ _ _ _ hr,BlockStress.radius_cyl];ring
  · rw [src];change dotProduct _ (s • _) = _
    simp [dotProduct_smul,dotProduct,cylinderAzimuth,Fin.sum_univ_three,Matrix.cons_val_two];ring

end
end Ericksen.Plane.Dilation
