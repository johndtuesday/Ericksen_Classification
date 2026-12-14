import Ericksen.PhysicalSphereProjectors
import Ericksen.SphereMetricTrace

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- A local physical realization of the relative inverse-metric trace on the
unit sphere. The forward deformation intertwines the same two generators. -/
def physicalSphereTraceAt {d : V} (f : BasedFrame d) (D Y : Generator 1) (G : V → Mat) : Prop :=
  (∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (D.field y)=Y.field (placed f.chart y)) ∧
  ∀ᶠ y in 𝓝 f.point,dot y y=1 → G y=pullMetric (inverseCoord f.chart) y

/-- An actual matched chart realizing the relative trace determines an
ambient strain germ, independently of the values assigned to G off the sphere. -/
theorem physical_trace_strain_germ {d : V} (f : BasedFrame d) (D Y : Generator 1)
    (center : Y.field 0=0) (G : V → Mat) (hx : dot f.point f.point=1) (data : physicalSphereTraceAt f D Y G) :
    (fun y=>(sphereMetricExtension Y G y).adjugate) =ᶠ[𝓝 f.point] spatialB f.chart := by
  have law := alignment_inverse_match f.chart D Y data.1
  have mem : ∀ᶠ y in 𝓝 f.point,y∈f.chart.target := f.chart.openTarget.mem_nhds (f.chart.mapsTo _ f.chart.hasBase)
  have eq:=sphere_metric_trace_recovers Y D center (inverseCoord f.chart) G f.point hx
    ((mem.mono fun _ h=>(f.chart.smoothInverse.contDiffAt (f.chart.openTarget.mem_nhds h)).differentiableAt (by simp)).and law) data.2
  exact (eq.fun_comp Matrix.adjugate).trans (inverse_metric_adjugate_strain f.chart f.inc.1)

/-- One common inverse-metric trace on the whole unit sphere, realized
locally there by actual matched charts, forces a single principal twist
label to vanish at all sphere marks in every participating physical chart. -/
theorem physical_sphere_trace_exclusion {d : V} (iso : IsolatedBrackets d)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (D Y : Generator 1) (center : Y.field 0=0)
    (G : V → Mat) (atlas : ∀ x,dot x x=1 → ∃ f : BasedFrame d,f.point=x ∧ physicalSphereTraceAt f D Y G) :
    ∃ i : Fin 3,∀ f : BasedFrame d,dot f.point f.point=1 → physicalSphereTraceAt f D Y G →
      principalTwist f.axes i f.point=0 := by
  let B:=fun y=>(sphereMetricExtension Y G y).adjugate
  have covered : sphereStrainAtlas d D Y B:=by
    intro x hx
    obtain ⟨f,rfl,h⟩:=atlas x hx
    exact ⟨f,rfl,h.1,physical_trace_strain_germ f D Y center G hx h⟩
  obtain ⟨i,van⟩:=physical_sphere_atlas_exclusion iso pos inj D Y center B covered
  exact ⟨i,fun f hx h=>van f hx (physical_trace_strain_germ f D Y center G hx h)⟩

/-- A fully twisting actual mark is incompatible with a complete regular
sphere trace that extends its matched physical germ. -/
theorem fully_twisting_excludes_sphere_trace {d : V} (iso : IsolatedBrackets d)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (D Y : Generator 1) (center : Y.field 0=0)
    (f : BasedFrame d) (hx : dot f.point f.point=1) (twist : ∀ i,principalTwist f.axes i f.point≠0) :
    ¬ ∃ G : V → Mat,physicalSphereTraceAt f D Y G ∧
      ∀ x,dot x x=1 → ∃ g : BasedFrame d,g.point=x ∧ physicalSphereTraceAt g D Y G := by
  rintro ⟨G,base,atlas⟩
  obtain ⟨i,flat⟩:=physical_sphere_trace_exclusion iso pos inj D Y center G atlas
  exact twist i (flat f hx base)
end
end Ericksen.Plane.Dilation
