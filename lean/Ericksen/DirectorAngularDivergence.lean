import Ericksen.DirectorSphereReduction
import Ericksen.QuotientSphereFlux

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Compatibility Matrix CylinderModes
open private Ericksen.Plane.radius_differential from Ericksen.SphericalNormLaplacian

/-- On the centered unit shell the radial reading e(r) is the radial dot product. -/
theorem director_shell_radial_read (e : V → V) (U : Mat) (ort : U.transpose*U=1) (z : ℝ×ℝ) :
    let x:=regularShellMark 0 U z
    normRadius x=1 ∧ along e normRadius x=dot x (e x) := by
  intro x
  let B : Mat:=fun i=>U.mulVec (polarDirections z.1 z.2 i)
  have orth : B*B.transpose=1:=mul_eq_one_comm.mp (polar_directions_orthogonal U ort z.1 z.2)
  have row : x=B 0 := by simp [x,regularShellMark,shellPoint,B]
  have sq : dot x x=1 := by simpa [row,dot,mul_apply] using congrArg (fun M : Mat=>M 0 0) orth
  have one : normRadius x=1:=by simp [normRadius,sq]
  have pos : 0<normRadius x:=by rw [one]; norm_num
  exact ⟨one,by simp [along,(Ericksen.Plane.radius_differential pos).fderiv,one,axisForm_apply]⟩

/-- The two oriented round-area flux components are precisely the meridional
and azimuthal readings of the tangent field V on the centered unit sphere. -/
theorem director_shell_flux_read (e : V → V) (Y : Generator 1) (U : Mat) (ω : ℝ)
    (center : Y.field 0=0) (ort : U.transpose*U=1) (det : U.det=1)
    (spin : Y.spin=ω • U.mulVec (basisVector 2)) (z : ℝ×ℝ) :
    let x:=regularShellMark 0 U z; let v:=directorSphereField Y e x
    angularQuotientFlux e 0 U ω z=(Real.sin z.1*dot (shellUnitRow U 1 z) v,dot (shellUnitRow U 2 z) v) := by
  intro x v
  let B : Mat:=fun i=>shellUnitRow U i z
  have gram : B*B.transpose=1:=mul_eq_one_comm.mp (polar_directions_orthogonal U ort z.1 z.2)
  have pair (i j : Fin 3) : dot (B i) (B j)=(1:Mat) i j:=congrArg (fun M : Mat=>M i j) gram
  have row : x=B 0:=by simp [x,B,shellUnitRow,regularShellMark,shellPoint]
  have ⟨one,rad⟩:=director_shell_radial_read e U ort z
  have rot:=shell_rotation_read Y U 1 ω ort det spin (polarDirections z.1 z.2 0)
  rw [(polar_spin_actions z.1 z.2).1] at rot
  simp only [one_smul,map_smul,Cartesian.linear_apply] at rot
  have vel := proper_centered_velocity Y 0 x center
  rw [sub_zero,row] at vel
  change Y.rotation (B 0)=ω • Real.sin z.1 • B 2 at rot
  rw [rot] at vel
  change Y.field (B 0)=B 0+ω • Real.sin z.1 • B 2 at vel
  have eq : v=e x-dot (B 0) (e x) • (B 0+ω • Real.sin z.1 • B 2) := by
    change normRadius x • e x-along e normRadius x • Y.field x=_
    change normRadius x=1 at one;change along e normRadius x=dot x (e x) at rad
    rw [one,one_smul,rad,row,vel]
  change (Real.sin z.1*dot (B 1) (e x),dot (B 2) (e x)-ω*Real.sin z.1*dot (B 0) (e x))=_
  change _=(Real.sin z.1*dot (B 1) v,dot (B 2) v)
  rw [eq]
  simp only [show dot=fun (u v : V)=>dotProduct u v from rfl,dotProduct_sub,dotProduct_smul,dotProduct_add,smul_eq_mul]
  change (Real.sin z.1*dot (B 1) (e x),_)=(Real.sin z.1*(dot (B 1) (e x)-dot (B 0) (e x)*(dot (B 1) (B 0)+ω*(Real.sin z.1*dot (B 1) (B 2)))),dot (B 2) (e x)-dot (B 0) (e x)*(dot (B 2) (B 0)+ω*(Real.sin z.1*dot (B 2) (B 2))))
  rw [pair 1 0,pair 1 2,pair 2 0,pair 2 2];simp;change dot (B 2) (e x)-ω*Real.sin z.1*dot (B 0) (e x)=_;ring

/-- The surface divergence in co-rotating coordinates, in round area density
form. No coordinate sine is divided out, including at the poles. -/
theorem director_angular_divergence (e : V → V) (Y : Generator 1) (U : Mat) (ω : ℝ)
    (center : Y.field 0=0) (ort : U.transpose*U=1) (det : U.det=1)
    (spin : Y.spin=ω • U.mulVec (basisVector 2)) (z : ℝ×ℝ)
    (reg : ContDiffAt ℝ 1 e (regularShellMark 0 U z))
    (move : let x:=regularShellMark 0 U z; Tilt.dir Y.field e x=Y.rotation (e x)) :
    let x:=regularShellMark 0 U z;let J:=angularQuotientFlux e 0 U ω
    fderiv ℝ (fun u=>(J u).1) z (1,0)+fderiv ℝ (fun u=>(J u).2) z (0,1)=
      Real.sin z.1*(vectorDiv e x-2*along e normRadius x) := by
  intro x J
  have law : fderiv ℝ e x (Y.field x)=e x+Y.rotation (e x)+(-e x) := by
    change fderiv ℝ e x (Y.field x)=_ at move;rw [move];abel
  have eq:=angular_quotient_divergence e Y 0 U ω center ort det spin z (-e x) reg law
  have rad := (director_shell_radial_read e U ort z).2
  change along e normRadius x=dot x (e x) at rad
  rw [rad];simp only [sub_zero] at eq
  change _ = Real.sin z.1*(vectorDiv e x-3*dot x (e x)-dot x (-e x)) at eq
  rw [eq,show dot x (-e x)= -dot x (e x) from dotProduct_neg ..];ring

end
end Ericksen.Plane.Dilation
