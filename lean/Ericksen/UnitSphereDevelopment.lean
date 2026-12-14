import Ericksen.PhysicalOrbitSection

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes KillingFlow

/-- Extend a physical unit-section placement along its source and target
similarity rays. The value assigned at the source center is immaterial. -/
def unitSphereDevelopment (F : V→V) (Y D : Generator 1) (q p x : V) :=
  properRay D p (F (unitOrbitFoot Y q x)) (centeredLogRadius q x)

/-- For arbitrary section values the radial construction intertwines
both similarity flows at every noncentral point and every real time. -/
theorem unit_development_equivariant (F : V→V) (Y D : Generator 1) (q p x : V) (t : ℝ) (nx : x≠q) :
    unitSphereDevelopment F Y D q p (properRay Y q x t)=properRay D p (unitSphereDevelopment F Y D q p x) t := by
  unfold unitSphereDevelopment
  rw [unit_orbit_foot_invariant Y q x t nx,(orbit_centered_time Y q x t nx).2,proper_ray_add]

/-- At a unit mark the extended placement agrees on a full Cartesian
neighborhood with the given local placement, by differential matching. -/
theorem unit_development_agrees (F : V→V) (Y D : Generator 1) (q p x : V) (cy : Y.field q=0) (cd : D.field p=0)
    (nx : x≠q) (unit : centeredLogRadius q x=0)
    (law : ∀ᶠ z in 𝓝 x,DifferentiableAt ℝ F z ∧ fderiv ℝ F z (Y.field z)=D.field (F z)) :
    unitSphereDevelopment F Y D q p =ᶠ[𝓝 x] F := by
  have near : Tendsto (fun z : V=>(z,-centeredLogRadius q z)) (𝓝 x) (𝓝 (x,0)):=by
    simpa [unit] using (continuousAt_id.prodMk (centered_log_radius_smooth q x nx).continuousAt.neg).tendsto
  filter_upwards [near.eventually (proper_flow_match Y D q p cy cd F x law)] with z eq
  change F (unitOrbitFoot Y q z)=properRay D p (F z) (-centeredLogRadius q z) at eq
  rw [unitSphereDevelopment,eq,←proper_ray_add,add_neg_cancel,(proper_ray_time D p (F z) cd 0).1]

/-- Physical data near the entire unit section. A single placement is
C² at each mark with unit determinant there and matches the velocities
on a neighborhood of each mark. No condition away from this section is imposed. -/
def unitSpherePlacement (F : V→V) (Y D : Generator 1) (q : V) : Prop :=
  ∀ x,x≠q → centeredLogRadius q x=0 →
    ContDiffAt ℝ 2 F x ∧ (chartJac F x).det=1 ∧ ∀ᶠ z in 𝓝 x,fderiv ℝ F z (Y.field z)=D.field (F z)

/-- The radial development has all the forward physical laws on the
whole punctured space from unit-section data alone. The unit determinant
is transported by the rotations in the two rulers. -/
theorem unit_development_local_placement (F : V→V) (Y D : Generator 1) (q p : V)
    (cy : Y.field q=0) (cd : D.field p=0) (data : unitSpherePlacement F Y D q) :
    puncturedLocalPlacement (unitSphereDevelopment F Y D q p) Y D q := by
  let A:=unitSphereDevelopment F Y D q p
  have reg (x : V) (nx : x≠q) : ContDiffAt ℝ 2 A x:=by
    have h:=unit_orbit_foot_data Y q x cy nx
    let coords:=fun z=>(F (unitOrbitFoot Y q z),centeredLogRadius q z)
    have dcoords : ContDiffAt ℝ 2 coords x:=((data _ h.1 h.2.1).1.comp x (unit_orbit_foot_smooth Y q x nx)).prodMk (centered_log_radius_smooth q x nx)
    exact (proper_ray_joint_smooth D p).contDiffAt (x:=coords x) |>.comp x dcoords
  intro x nx
  let a:=unitOrbitFoot Y q x;let t:=centeredLogRadius q x
  obtain ⟨na,ua,hit⟩:=unit_orbit_foot_data Y q x cy nx
  change properRay Y q a t=x at hit
  obtain ⟨atA,det,matchA⟩:=data _ na ua
  have agree : A =ᶠ[𝓝 a] F:=unit_development_agrees F Y D q p a cy cd na ua
    (((atA.eventually (by norm_num)).mono (fun _ h=>h.differentiableAt (by decide))).and matchA)
  have ja : chartJac A a=chartJac F a:=by
    ext i j;exact DFunLike.congr_fun ((agree.fun_comp (fun v : V=>v i)).fderiv_eq (𝕜:=ℝ)) (basisVector j)
  have eq:=proper_jacobian_transport Y D q p t A a ((eventually_ne_nhds na).mono fun z hz=>unit_development_equivariant F Y D q p z t hz)
    ((reg _ na).differentiableAt (by decide)) (hit.symm ▸ (reg x nx).differentiableAt (by decide))
  rw [hit] at eq
  have vol:=congrArg Matrix.det eq
  simp only [det_mul,rotation_det,mul_one,one_mul,ja] at vol
  have matchAt:=((reg x nx).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (proper_ray_time Y q x cy 0).2 (proper_ray_time Y q x cy 0).1.symm
  have path : (fun s=>A (properRay Y q x s))=properRay D p (A x):=funext fun s=>unit_development_equivariant F Y D q p x s nx
  have de:=(proper_ray_time D p (A x) cd 0).2
  have vel:=matchAt.unique (de.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq path))
  simpa only [(proper_ray_time Y q x cy 0).1,(proper_ray_time D p (A x) cd 0).1] using And.intro (reg x nx) (And.intro (vol.trans det) vel)

end
end Ericksen.Plane.Dilation
