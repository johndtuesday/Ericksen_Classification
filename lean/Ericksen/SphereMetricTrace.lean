import Ericksen.ProperRayTransport
import Ericksen.PhysicalProperPressures
import Ericksen.PhysicalInverseGerms

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes KillingFlow
open private Ericksen.Plane.radius_square from Ericksen.SphericalNormLaplacian

/-- Move a noncentral spatial point along its own proper similarity orbit
to unit radius. The angle includes the spin during the logarithmic time. -/
def sphereOrbitReturn (Y : Generator 1) (y : V) : V := properRay Y 0 y (-Real.log (normRadius y))

/-- The return lands exactly on the unit sphere at every positive radius. -/
theorem sphere_orbit_return_unit (Y : Generator 1) (y : V) (pos : 0<normRadius y) :
    dot (sphereOrbitReturn Y y) (sphereOrbitReturn Y y)=1 := by
  unfold sphereOrbitReturn properRay
  simp only [zero_add,sub_zero,Real.exp_neg,Real.exp_log pos]
  change dotProduct _ _=1
  rw [smul_dotProduct,dotProduct_smul]
  change (normRadius y)⁻¹*((normRadius y)⁻¹*dot _ _)=1
  rw [dot_preserved,←Ericksen.Plane.radius_square,pow_two];field_simp

/-- The return fixes each unit sphere mark and is continuous there. -/
theorem sphere_orbit_return_germ (Y : Generator 1) (x : V) (hx : dot x x=1) :
    sphereOrbitReturn Y x=x ∧ Tendsto (sphereOrbitReturn Y) (𝓝 x) (𝓝 x) := by
  have rx : normRadius x=1:=by simp [normRadius,hx]
  have base : sphereOrbitReturn Y x=x:=by simp [sphereOrbitReturn,rx,properRay,rotation_zero]
  have rad : Continuous normRadius:=by unfold normRadius dot;fun_prop
  have logR:=(rad.continuousAt (x:=x)).log (by simp [rx])
  refine ⟨base,?_⟩
  conv_rhs => rw [←base]
  exact ((proper_ray_joint_continuous Y 0).continuousAt.comp (continuousAt_id.prodMk logR.neg)).tendsto

/-- Extend a metric trace off the sphere by the proper flow's orthogonal
conjugation. Only values on the unit section are sampled at positive radius. -/
def sphereMetricExtension (Y : Generator 1) (G : V → Mat) (y : V) : Mat :=
  BlockStress.conjugate (rotationMatrix (sphereRotation 0 Y.spin) (Real.log (normRadius y))) (G (sphereOrbitReturn Y y))

/-- For a matched map, agreement with its Gram on the sphere as a relative
germ uniquely determines its full ambient Gram germ at the mark. -/
theorem sphere_metric_trace_recovers (Y D : Generator 1) (center : Y.field 0=0)
    (F : V → V) (G : V → Mat) (x : V) (hx : dot x x=1)
    (law : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ F y ∧ fderiv ℝ F y (Y.field y)=D.field (F y))
    (trace : ∀ᶠ y in 𝓝 x,dot y y=1 → G y=pullMetric F y) :
    sphereMetricExtension Y G =ᶠ[𝓝 x] pullMetric F := by
  obtain ⟨p,cd,_,_⟩:=D.unique_center one_ne_zero
  have rx : normRadius x=1:=by simp [normRadius,hx]
  have rad : Continuous normRadius:=by unfold normRadius dot;fun_prop
  have logR : Tendsto (fun y=>Real.log (normRadius y)) (𝓝 x) (𝓝 0):=by
    simpa only [rx,Real.log_one] using ((rad.continuousAt (x:=x)).log (by simp [rx])).tendsto
  have back:=(sphere_orbit_return_germ Y x hx).2
  have pos : ∀ᶠ y in 𝓝 x,0<normRadius y:=rad.continuousAt.eventually (lt_mem_nhds (by simp [rx]))
  filter_upwards [(back.prodMk_nhds logR).eventually (proper_metric_covariance Y D 0 p center cd F x law),
    back.eventually trace,pos] with y lawAt tr hp
  have undo : properRay Y 0 (sphereOrbitReturn Y y) (Real.log (normRadius y))=y:=by
    rw [sphereOrbitReturn,←proper_ray_add,add_neg_cancel,(proper_ray_time Y 0 y center 0).1]
  simpa only [sphereMetricExtension,tr (sphere_orbit_return_unit Y y hp),undo] using lawAt.symm

/-- For an isochoric chart the adjugate of its inverse Gram is its spatial
strain throughout a neighborhood of the mark. -/
theorem inverse_metric_adjugate_strain (c : Chart) (iso : isochoric c) :
    (fun y=>(pullMetric (inverseCoord c) y).adjugate) =ᶠ[𝓝 (placed c c.base.coords)] spatialB c := by
  filter_upwards [inverse_strain_germ c iso,c.openTarget.mem_nhds (c.mapsTo _ c.hasBase)] with y hy dom
  have df : DifferentiableAt ℝ (inverseCoord c) y := (c.smoothInverse.contDiffAt (c.openTarget.mem_nhds dom)).differentiableAt (by simp)
  change ((chartJac (inverseCoord c) y).transpose*chartJac (inverseCoord c) y).adjugate=spatialB c y
  rw [chartJac_eq df,adjugate_mul_distrib,←adjugate_transpose];exact hy.2
end
end Ericksen.Plane.Dilation
