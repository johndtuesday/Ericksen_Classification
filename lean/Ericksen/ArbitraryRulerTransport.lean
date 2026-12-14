import Ericksen.ArbitraryRulerDivergence

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Matrix Local Phase Compatibility Frame Cartesian CylinderModes
open private Ericksen.Plane.radius_differential from Ericksen.SphericalNormLaplacian

/-- The density-weighted coordinate components of any tangent vector field
push forward to sine times the field. Only tangency at the mark is needed. -/
theorem tangent_ruler_push (A : V → V) (U : Mat) (ort : U.transpose*U=1) (det : U.det=1)
    (z : ℝ×ℝ) (tangent : let x:=regularShellMark 0 U z; dot x (A x)=0) :
    let S:=regularShellMark 0 U
    fderiv ℝ S z (angularQuotientFlux A 0 U 0 z)=Real.sin z.1 • A (S z) := by
  intro S
  let radial : Generator 1 := ⟨0,0,by intro v w; simp [dot]⟩
  have spin : radial.spin = (0:ℝ) • U.mulVec (basisVector 2) := by
    ext i; fin_cases i <;> simp [radial,Generator.spin]
  have ⟨one,rad⟩ := director_shell_radial_read A U ort z
  have push := director_angular_push A radial U 0 (by simp [radial,Generator.field]) ort det spin z
  simpa only [directorSphereField,one,one_smul,rad,tangent,zero_smul,sub_zero] using push

/-- In any oriented ruler the measured flux pushes to the physical
horizontal representative multiplied by the area density. -/
theorem director_ruler_push (e : V → V) (Y : Generator 1) (U : Mat)
    (center : Y.field 0=0) (ort : U.transpose*U=1) (det : U.det=1) (z : ℝ×ℝ) :
    let S:=regularShellMark 0 U
    fderiv ℝ S z (angularQuotientFlux (directorSphereField Y e) 0 U 0 z)=
      Real.sin z.1 • directorSphereField Y e (S z) := by
  apply tangent_ruler_push _ U ort det z
  apply director_horizontal_radial_pair Y center
  rw [(director_shell_radial_read e U ort z).1]; norm_num

/-- Dividing the arbitrary-ruler flux by its nonzero density recovers the
physical vector under the actual derivative of the spherical parametrization. -/
theorem director_ruler_velocity_push (e : V → V) (Y : Generator 1) (U : Mat)
    (center : Y.field 0=0) (ort : U.transpose*U=1) (det : U.det=1) (z : ℝ×ℝ)
    (regular : Real.sin z.1≠0) :
    let S:=regularShellMark 0 U
    fderiv ℝ S z ((Real.sin z.1)⁻¹ • angularQuotientFlux (directorSphereField Y e) 0 U 0 z)=
      directorSphereField Y e (S z) := by
  intro S; rw [map_smul,director_ruler_push e Y U center ort det z,smul_smul,inv_mul_cancel₀ regular,one_smul]

/-- The nonlinear helicity equation in the two actual angular coordinates.
The density multiplies both the tangent velocity and the transport weight. -/
theorem director_ruler_helicity (e : V → V) (Y : Generator 1) (U : Mat)
    (center : Y.field 0=0) (ort : U.transpose*U=1) (det : U.det=1)
    (z : ℝ×ℝ)
    (reg : ContDiffAt ℝ 2 e (regularShellMark 0 U z))
    (unit : (fun y=>dot (e y) (e y)) =ᶠ[𝓝 (regularShellMark 0 U z)] fun _=>1)
    (bal : ∃ p,pressureBalances (Tilt.tensor e e) p (regularShellMark 0 U z))
    (moves : Tilt.dir Y.field e =ᶠ[𝓝 (regularShellMark 0 U z)] fun y=>Y.rotation (e y)) :
    let S:=regularShellMark 0 U;let x:=S z;let h:=directorHelicity e ∘ S
    fderiv ℝ h z (angularQuotientFlux (directorSphereField Y e) 0 U 0 z)=
      (Real.sin z.1*(dot x (e x)-2*vectorDiv e x))*h z := by
  intro S x h
  let H:=fun y=>normRadius y*directorHelicity e y
  have ⟨one,rad⟩:=director_shell_radial_read e U ort z
  change normRadius x=1 at one;change along e normRadius x=dot x (e x) at rad
  have pos : 0<normRadius x:=by rw [one];norm_num
  have dh : DifferentiableAt ℝ H x:=(Ericksen.Plane.radius_differential pos).differentiableAt.mul
    ((director_helicity_regular reg).differentiableAt le_rfl)
  have funEq : h=H ∘ S:=by
    funext w;change directorHelicity e (S w)=normRadius (S w)*directorHelicity e (S w)
    rw [(director_shell_radial_read e U ort w).1,one_mul]
  have transport := (director_sphere_helicity Y center reg unit bal moves pos).2.2
  change fderiv ℝ H x (directorSphereField Y e x)=(along e normRadius x-2*normRadius x*vectorDiv e x)*H x at transport
  rw [one,rad] at transport
  rw [funEq,fderiv_comp z dh ((regular_shell_mark_smooth 0 U).differentiable (by decide) z),
    ContinuousLinearMap.comp_apply,director_ruler_push e Y U center ort det z,map_smul]
  change Real.sin z.1*fderiv ℝ H x (directorSphereField Y e x)=_*H x
  rw [transport];ring

end
end Ericksen.Plane.Dilation
