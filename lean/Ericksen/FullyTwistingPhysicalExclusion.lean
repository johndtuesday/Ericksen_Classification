import Ericksen.PolarPhysicalNormalization
import Ericksen.FullyTwistingRotatingPair
namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Set Topology Local Cartesian Phase Frame Compatibility Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- A nonzero Cartesian rotation cannot annihilate a whole translated neighborhood,
even if the marked point itself lies on the rotation axis. -/
theorem pole_axis_empty_germ (Y : Generator 1) (spin : Y.spin≠0) (b z : V) :
    ¬(∀ᶠ y in 𝓝 z,Y.rotation (y-b)=0) := by
  intro h
  have eq : (fun y=>Y.rotation (y-b)) =ᶠ[𝓝 z] fun _=>0:=h
  have deriv : HasFDerivAt (fun y=>Y.rotation (y-b)) Y.rotation z:=by
    simpa using Y.rotation.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const b)
  exact ((rotation_nonzero_iff_spin Y).mpr spin) (by rw [←deriv.fderiv,eq.fderiv_eq];simp)

/-- On an actual physical germ, any matched unit-rate pair with nonzero spatial
spin forces a zero principal twist at the original mark, including on its axis.
No algebraic dimension bound or assumption on the material spin is required. -/
theorem rotating_physical_exclusion {d : V} (pos : ∀ j,0<d j) (inj : Function.Injective d)
    (D Y : Generator 1) (spin : Y.spin≠0) (f : BasedFrame d)
    (law : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (D.field y)=Y.field (placed f.chart y)) :
    ∃ j,principalTwist f.axes j f.point=0 := by
  by_contra! tw
  obtain ⟨a,cd,_,_⟩:=D.unique_center one_ne_zero
  obtain ⟨b,cy,_,_⟩:=Y.unique_center one_ne_zero
  let c:=f.chart
  have mem:=c.mapsTo _ c.hasBase
  have base : inverseCoord c f.point=c.base.coords:=congrArg Material.coords (c.leftInv _ c.hasBase)
  have lim : Tendsto (inverseCoord c) (𝓝 f.point) (𝓝 c.base.coords):=by
    rw [←base];exact (c.smoothInverse.contDiffAt (c.openTarget.mem_nhds mem)).continuousAt.tendsto
  have near : ∀ᶠ z in 𝓝 f.point,∀ j,principalTwist f.axes j z≠0:=eventually_all.mpr fun j=>
    (principalTwist_continuousAt f.frame.self_of_nhds.2.2.2 j).eventually_ne (tw j)
  apply pole_axis_empty_germ Y spin b f.point
  filter_upwards [lim.eventually (based_meridian_rebase f),lim.eventually (eventually_eventually_nhds.mpr law),
    c.openTarget.mem_nhds mem,near] with z available ps inside nz
  by_contra off
  obtain ⟨_,g,eq,axes⟩:=available
  have p : g.point=z:=by rw [BasedFrame.point,eq];exact congrArg Current.coords (c.rightInv _ inside)
  obtain ⟨j,hj⟩:=pole_off_axis_exclusion pos inj D Y a b cd cy g (p.symm ▸ off) (by rw [eq];exact ps)
  exact nz j (by simpa only [axes,p] using hj)

/-- The dimension hypothesis for this fixed positive simple spectrum excludes
three simultaneous nonzero principal twists at any marked incompressible
universally equilibrated physical frame. -/
theorem dimension_bound_excludes_full_twist {d : V} (f : BasedFrame d) (pos : ∀ j,0<d j)
    (inj : Function.Injective d) (bound : DimensionBound d) : ∃ j,principalTwist f.axes j f.point=0 := by
  by_contra! tw
  obtain ⟨D,Y,_,spin,law,_⟩:=fully_twisting_unique_rotating_pair f pos inj bound tw
  obtain ⟨j,hj⟩:=rotating_physical_exclusion pos inj D Y spin f law
  exact tw j hj

/-- The based geometric exclusion holds throughout a spatial neighborhood of the
original mark, using the original axes and spectrum at all the rebased points. -/
theorem dimension_bound_twist_germ {d : V} (f : BasedFrame d) (pos : ∀ j,0<d j)
    (inj : Function.Injective d) (bound : DimensionBound d) : ∀ᶠ z in 𝓝 f.point,∃ j,principalTwist f.axes j z=0 := by
  let c:=f.chart
  have mem:=c.mapsTo _ c.hasBase
  have base : inverseCoord c f.point=c.base.coords:=congrArg Material.coords (c.leftInv _ c.hasBase)
  have lim : Tendsto (inverseCoord c) (𝓝 f.point) (𝓝 c.base.coords):=by
    rw [←base];exact (c.smoothInverse.contDiffAt (c.openTarget.mem_nhds mem)).continuousAt.tendsto
  filter_upwards [lim.eventually (based_meridian_rebase f),c.openTarget.mem_nhds mem] with z available inside
  obtain ⟨_,g,eq,axes⟩:=available
  have p : g.point=z:=by rw [BasedFrame.point,eq];exact congrArg Current.coords (c.rightInv _ inside)
  simpa only [axes,p] using dimension_bound_excludes_full_twist g pos inj bound
end
end Ericksen.Plane.Dilation
