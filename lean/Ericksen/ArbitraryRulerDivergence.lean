import Ericksen.AngularVelocityIndex

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Matrix Local Phase Compatibility Frame Cartesian CylinderModes
open private Ericksen.Plane.radius_differential from Ericksen.SphericalNormLaplacian

/-- Regularity through analytic order of the Euclidean radius away from its center. -/
theorem director_radius_regular {x : V} (pos : 0 < normRadius x) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n normRadius x := by
  have sq : ContDiffAt ℝ n (fun y : V => dot y y) x := ContDiffAt.sum fun i _ =>
    (ContinuousLinearMap.proj (R:=ℝ) i : V →L[ℝ] ℝ).contDiff.contDiffAt.mul
      (ContinuousLinearMap.proj (R:=ℝ) i : V →L[ℝ] ℝ).contDiff.contDiffAt
  exact sq.sqrt (Real.sqrt_pos.mp pos).ne'

/-- A C² director gives a C¹ horizontal representative on the punctured space. -/
theorem director_horizontal_regular (Y : Generator 1) {e : V → V} {x : V}
    (reg : ContDiffAt ℝ 2 e x) (pos : 0 < normRadius x) :
    ContDiffAt ℝ 1 (directorSphereField Y e) x := by
  have dr := director_radius_regular pos 2
  have er := reg.of_le (show (1:WithTop ℕ∞) ≤ 2 by decide)
  have yr : ContDiffAt ℝ 1 Y.field x :=
    ((contDiffAt_const.smul contDiffAt_id).add Y.rotation.contDiff.contDiffAt).add contDiffAt_const
  exact ((director_radius_regular pos 1).smul er).sub
    (((dr.fderiv_right (m:=1) (by decide)).clm_apply er).smul yr)

/-- The horizontal representative has zero Cartesian radial pairing on every
punctured sphere, without regularity or equilibrium assumptions on the director. -/
theorem director_horizontal_radial_pair (Y : Generator 1) (center : Y.field 0=0)
    (e : V → V) {x : V} (pos : 0 < normRadius x) :
    dot x (directorSphereField Y e x)=0 := by
  have tangent : along (directorSphereField Y e) normRadius x=0 := by
    simp only [along,directorSphereField,map_sub,map_smul,smul_eq_mul]
    change normRadius x * along e normRadius x - along e normRadius x * along Y.field normRadius x = 0
    rw [director_radius_rate Y center pos]; ring
  rw [along,(Ericksen.Plane.radius_differential pos).fderiv] at tangent
  change (normRadius x)⁻¹ * dot x (directorSphereField Y e x)=0 at tangent
  exact (mul_eq_zero.mp tangent).resolve_left (inv_ne_zero pos.ne')

/-- For a field tangent to nearby centered spheres, its radial derivative has
zero radial component. The tangency is a neighborhood hypothesis. -/
theorem tangent_radial_derivative {A : V → V} {x : V} (da : DifferentiableAt ℝ A x)
    (tangent : (fun y => dot y (A y)) =ᶠ[𝓝 x] fun _ => 0) :
    dot x (fderiv ℝ A x x)=0 := by
  have eq := Tilt.dot_derivative id id A (x:=x) differentiableAt_id da
  change along id (fun y => dot y (A y)) x = dot (Tilt.dir id id x) (A x) + dot x (fderiv ℝ A x x) at eq
  rw [Tilt.along_eq tangent] at eq
  have ax : dot x (A x)=0 := tangent.self_of_nhds
  simpa [along,Tilt.dir,ax] using eq.symm

/-- In any oriented orthogonal ruler the derivative of the round-area flux
of a locally sphere-tangent field equals sine times its ambient divergence. -/
theorem tangent_arbitrary_ruler_divergence (A : V → V) (U : Mat) (z : ℝ×ℝ)
    (ort : U.transpose*U=1) (det : U.det=1)
    (reg : ContDiffAt ℝ 1 A (regularShellMark 0 U z))
    (tangent : (fun y => dot y (A y)) =ᶠ[𝓝 (regularShellMark 0 U z)] fun _ => 0) :
    let x:=regularShellMark 0 U z; let J:=angularQuotientFlux A 0 U 0
    fderiv ℝ (fun w=>(J w).1) z (1,0)+fderiv ℝ (fun w=>(J w).2) z (0,1)=
      Real.sin z.1*vectorDiv A x := by
  intro x J
  let radial : Generator 1 := ⟨0,0,by intro v w; simp [dot]⟩
  let W := fderiv ℝ A x x - A x
  have spin : radial.spin = (0:ℝ) • U.mulVec (basisVector 2) := by
    ext i; fin_cases i <;> simp [radial,Generator.spin]
  have law : fderiv ℝ A x (radial.field x) = A x + radial.rotation (A x) + W := by
    simp [radial,W,Generator.field]
  have eq := angular_quotient_divergence A radial 0 U 0 (by simp [radial,Generator.field])
    ort det spin z W reg law
  have ax : dot x (A x)=0 := tangent.self_of_nhds
  have dw : dot x W=0 := by
    change dotProduct x (_ - _) = 0
    rw [dotProduct_sub]
    change dot x (fderiv ℝ A x x) - dot x (A x)=0
    rw [tangent_radial_derivative (reg.differentiableAt le_rfl) tangent,ax,sub_zero]
  change _ = Real.sin z.1 * (vectorDiv A x - 3*dot (x-0) (A x)-dot (x-0) W) at eq
  simpa only [sub_zero,ax,dw,mul_zero] using eq

/-- Stage 19's arbitrary-ruler divergence identity. Co-rotation is needed
only at the marked point. The chart may be evaluated at either pole. -/
theorem director_arbitrary_ruler_divergence (e : V → V) (Y : Generator 1) (U : Mat) (z : ℝ×ℝ)
    (center : Y.field 0=0) (ort : U.transpose*U=1) (det : U.det=1)
    (reg : ContDiffAt ℝ 2 e (regularShellMark 0 U z))
    (move : let x:=regularShellMark 0 U z; Tilt.dir Y.field e x=Y.rotation (e x)) :
    let x:=regularShellMark 0 U z; let J:=angularQuotientFlux (directorSphereField Y e) 0 U 0
    fderiv ℝ (fun w=>(J w).1) z (1,0)+fderiv ℝ (fun w=>(J w).2) z (0,1)=
      Real.sin z.1*(vectorDiv e x-2*along e normRadius x) := by
  intro x J
  have one := (director_shell_radial_read e U ort z).1
  have pos : 0 < normRadius x := by rw [one]; norm_num
  have near := (director_radius_regular pos 1).continuousAt.eventually (lt_mem_nhds pos)
  have tangent := near.mono fun y hy => director_horizontal_radial_pair Y center e hy
  rw [tangent_arbitrary_ruler_divergence _ U z ort det (director_horizontal_regular Y reg pos) tangent,
    director_sphere_divergence Y center (reg.differentiableAt (by decide)) move pos,one,one_mul]

end
end Ericksen.Plane.Dilation
