import Ericksen.SphereFrameRegularity

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes
open scoped ContDiff

/-- Along a physical great circle the actual radius is constant and the
radial direction is exactly the rotating first row at every parameter. -/
theorem cone_circle_radial (p : V) {r : ℝ} (hr : 0<r) (E : Mat) (ort : E.transpose*E=1) (i : Fin 2) (t : ℝ) :
    coneRadius p (coneCircle p r E i.succ t)=r ∧
    coneUnit p (coneCircle p r E i.succ t)=circleRuler E i t 0 :=
  by
    let U:=circleRuler E i t
    have eq : coneCircle p r E i.succ t=p+r • U 0:=rfl
    rw [eq];exact cone_radius_ray p hr U (circle_ruler_orthogonal E ort i t)

/-- The angular fields preserve the physical radius and carry the radial
unit direction to their own unit tangent rows. -/
theorem sphere_radial_derivatives (T : V → Mat) (p x : V) (hr : 0<coneRadius p x)
    (hv : 0<coneSpeed T p x) (i : Fin 2) :
    along (sphereField T p i) (coneRadius p) x=0 ∧
    Tilt.dir (sphereField T p i) (coneUnit p) x=coneFrame T p x i.succ := by
  let r:=coneRadius p x
  let B:=coneFrame T p x
  let c:=coneCircle p r B i.succ
  obtain ⟨ort,point,_⟩:=cone_frame_orthogonal T p x hr hv
  have c0:c 0=x:=by simpa [c,coneCircle] using point.symm
  have dc:HasDerivAt c (r • B i.succ) 0:=cone_circle_velocity .. 
  obtain ⟨dρ,de⟩:=cone_radial_regular p x hr
  have entry:=cone_circle_radial p hr B ort i
  have rad : (fun t=>coneRadius p (c t))=fun _=>r := funext fun t=>(entry t).1
  have unit : (fun t=>coneUnit p (c t))=fun t=>Real.cos t • B 0+Real.sin t • B i.succ :=
    funext fun t=>(entry t).2
  have dr:=((c0 ▸ dρ : ContDiffAt ℝ 2 (coneRadius p) (c 0)).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt 0 dc
  have du:=((c0 ▸ de : ContDiffAt ℝ 2 (coneUnit p) (c 0)).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt 0 dc
  have dt : HasDerivAt (fun t : ℝ=>Real.cos t • B 0+Real.sin t • B i.succ) (B i.succ) 0 := by
    simpa using (((Real.hasDerivAt_cos 0).smul_const (B 0)).add ((Real.hasDerivAt_sin 0).smul_const (B i.succ)))
  change HasDerivAt (fun t=>coneRadius p (c t)) _ 0 at dr
  change HasDerivAt (fun t=>coneUnit p (c t)) _ 0 at du
  rw [rad,c0] at dr;rw [unit,c0] at du
  exact ⟨dr.unique (hasDerivAt_const 0 r),du.unique dt⟩

/-- In the canonical frame the two covector readings are speed and zero. -/
theorem canonical_angular_readings (T : V → Mat) (p x : V) (hr : 0<coneRadius p x) (hv : 0<coneSpeed T p x) :
    let B:=coneFrame T p x
    let G:=sphereGram T p (coneRadius p x) B
    angularCovector G 0=coneSpeed T p x ∧ angularCovector G 1=0 := by
  intro B G
  obtain ⟨ort,point,w⟩:=cone_frame_orthogonal T p x hr hv
  have comp:=(cone_gradient_readings T p hr B ort).2.1
  rw [←point,w] at comp
  have proj (i : Fin 2) : angularCovector G i=coneSpeed T p x*dotProduct (B 1) (B i.succ) := by
    rw [←comp];exact smul_dotProduct ..
  constructor
  · rw [proj];change _*dot (B 1) (B 1)=_;rw [sphere_row_dot ort];simp
  · rw [proj];change _*dot (B 1) (B 2)=_;rw [sphere_row_dot ort];simp

end
end Ericksen.Plane.Dilation
