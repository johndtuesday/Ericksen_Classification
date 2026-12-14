import Ericksen.PolarMetricBalanceCover

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- The full relative orbit covector vanishes on the shared orbit direction
when the two velocities are nonzero and the derivative of the placement
matches them at the point. -/
theorem pole_relative_horizontal (F : V→V) (Y D : Generator 1) (y : V)
    (s : Y.field y≠0) (t : D.field (F y)≠0)
    (matchF : fderiv ℝ F y (Y.field y)=D.field (F y)) :
    ((poleVelocityForm (D.field (F y))).comp (fderiv ℝ F y)-poleVelocityForm (Y.field y)) (Y.field y)=0 := by
  have a : dot (Y.field y) (Y.field y)≠0:=fun eq=>s (dotProduct_self_eq_zero.mp eq)
  have b : dot (D.field (F y)) (D.field (F y))≠0:=fun eq=>t (dotProduct_self_eq_zero.mp eq)
  simp [matchF,pole_velocity_form_apply,a,b]

/-- Sharp squared norm comparison for restricting an orbit-horizontal
covector to a fixed Cartesian plane. The eliminated axial component is
controlled by the transverse speed divided by the axial speed. -/
theorem pole_transverse_norm_comparison (L : V→L[ℝ]ℝ) (v : V) (horizontal : L v=0) :
    let a:=fun i : Fin 3=>L (basisVector i)
    (v 2)^2*((a 0)^2+(a 1)^2+(a 2)^2)≤((v 0)^2+(v 1)^2+(v 2)^2)*((a 0)^2+(a 1)^2) := by
  intro a
  have eq : v 0*a 0+v 1*a 1+v 2*a 2=0:=by
    convert horizontal using 1
    conv_rhs => rw [←basis_sum v,map_sum]
    simp [a,Fin.sum_univ_three]
  have axial : v 2*a 2= -(v 0*a 0+v 1*a 1):=by linarith
  have squared:=congrArg (fun z : ℝ=>z^2) axial
  change (v 2*a 2)^2=(-(v 0*a 0+v 1*a 1))^2 at squared
  nlinarith only [squared,sq_nonneg (v 0*a 1-v 1*a 0)]

/-- In the spin-adapted ruler the complete centered proper generator has
the expected two rotating transverse components and axial component z. -/
theorem pole_posed_velocity (Y : Generator 1) (U : Mat) (ort : U.transpose*U=1) (det : U.det=1)
    (ω : ℝ) (spin : Y.spin=ω • U.mulVec (basisVector 2)) (cen : Y.field 0=0) (y : V) :
    (polarRulerGenerator Y U).field y=![y 0-ω*y 1,y 1+ω*y 0,y 2] := by
  have tr : Y.translation=0:=by simpa [Generator.field] using cen
  have rot : Y.rotation (U.mulVec y)=U.mulVec (ω • crossProduct (basisVector 2) y):=by
    rw [Y.rotation_eq_cross,spin,map_smul,LinearMap.smul_apply,proper_cross_image U ort det,mulVec_smul]
  change (1:ℝ) • y+U.transpose.mulVec (Y.rotation (U.mulVec y))+U.transpose.mulVec Y.translation=_
  rw [rot,mulVec_mulVec,ort,one_mulVec,tr];ext i;fin_cases i <;>
    simp [crossProduct,basisVector,Matrix.cons_val_two,vecHead,vecTail] <;> ring

/-- On the near-pole slab with transverse radius at most one and axial height
at least one half, the Euclidean covector norm squared is at most
(5+4ω²) times its transverse squared length. The constant is independent of
the lifted angle and of the finite placement. -/
theorem pole_slab_covector_bound (L : V→L[ℝ]ℝ) (Y : Generator 1) (U : Mat)
    (ort : U.transpose*U=1) (det : U.det=1) (ω : ℝ) (spin : Y.spin=ω • U.mulVec (basisVector 2))
    (cen : Y.field 0=0) (y : V) (height : 1/2≤|y 2|) (radius : (y 0)^2+(y 1)^2≤1)
    (horizontal : L ((polarRulerGenerator Y U).field y)=0) :
    let a:=fun i : Fin 3=>L (basisVector i)
    (a 0)^2+(a 1)^2+(a 2)^2≤(5+4*ω^2)*((a 0)^2+(a 1)^2) := by
  intro a
  have comp:=pole_transverse_norm_comparison L _ horizontal
  rw [pole_posed_velocity Y U ort det ω spin cen y] at comp
  change (y 2)^2*((a 0)^2+(a 1)^2+(a 2)^2)≤((y 0-ω*y 1)^2+(y 1+ω*y 0)^2+(y 2)^2)*((a 0)^2+(a 1)^2) at comp
  let T:=(a 0)^2+(a 1)^2
  have small : (y 2)^2≥1/4:=by nlinarith [sq_le_sq₀ (by norm_num : (0:ℝ)≤1/2) (abs_nonneg (y 2)) |>.mpr height,sq_abs (y 2)]
  have vel : (y 0-ω*y 1)^2+(y 1+ω*y 0)^2≤1+ω^2:=by
    nlinarith only [mul_le_mul_of_nonneg_left radius (show 0≤1+ω^2 by positivity)]
  have j:=mul_le_mul_of_nonneg_right vel (show 0≤T from add_nonneg (sq_nonneg _) (sq_nonneg _))
  have h:=mul_le_mul_of_nonneg_right small (sq_nonneg (a 2))
  dsimp only [T] at j
  nlinarith only [h,comp,j]

end
end Ericksen.Plane.Dilation
