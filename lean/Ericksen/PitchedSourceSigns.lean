import Ericksen.PitchedForwardSection

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix ScrewExterior Compatibility AmbientGerm

/-- The target principal frame evaluated along the placement diagonalizes
the left strain read directly from the Cartesian forward Jacobian. -/
theorem source_spatial_axes_germ {d : V} (h : BasedFrame d) :
    ∀ᶠ x in 𝓝 h.chart.base.coords,ContinuousAt (h.axes ∘ placed h.chart) x ∧
      OrientedReading d (jac (placed h.chart) x*(jac (placed h.chart) x).transpose) (h.axes (placed h.chart x)) := by
  let c := h.chart
  have ct : ContinuousAt (placed c) c.base.coords := (c.smooth.contDiffAt (c.openSource.mem_nhds c.hasBase)).continuousAt
  filter_upwards [c.openSource.mem_nhds c.hasBase,ct.eventually h.frame] with x hx fr
  have cont : ContinuousAt h.axes (placed c x) :=
    continuousAt_pi.mpr fun i=>continuousAt_pi.mpr fun j=>(fr.2.2.2 i j).continuousAt
  have inv : inverseCoord c (placed c x)=x := congrArg Material.coords (c.leftInv _ hx)
  refine ⟨cont.comp (c.smooth.contDiffAt (c.openSource.mem_nhds hx)).continuousAt,fr.1,fr.2.1,?_⟩
  have tensor := fr.2.2.1
  change jac (placed c) (inverseCoord c (placed c x))*(jac (placed c) (inverseCoord c (placed c x))).transpose=_ at tensor
  rwa [inv] at tensor

/-- Full forward-germ agreement determines the continuous local principal
frame charts on the source meridian, after rotation into the target axes. -/
theorem source_screw_frame_atlas {d : V} {X : Type*} [TopologicalSpace X]
    {mark : X → V} (cm : Continuous mark) (S : C(X,AmbientGerm mark)) (sec_ : ∀ u,(S u).base=u) :
    ∃ B : X → Mat,∀ u (h : BasedFrame d),h.chart.base.coords=mark u → S u∈graph (placed h.chart) univ →
      let U := fun v=>h.axes (placed h.chart (mark v))
      ∀ᶠ v in 𝓝 u,ContinuousAt U v ∧ OrientedReading d (B v) (U v) := by
  let read := fun (F : V → V) x=>jac F x*(jac F x).transpose
  have loc (F H : V → V) (x : V) (same : F=ᶠ[𝓝 x] H) : read F x=read H x := by
    have e : jac F x=jac H x := by unfold jac; rw [same.fderiv_eq]
    simp only [read,e]
  obtain ⟨B,law⟩ := local_reading_of_section S sec_ read loc
  refine ⟨B,fun u h point member=>?_⟩
  intro U
  have local_ := source_spatial_axes_germ h
  rw [point] at local_
  filter_upwards [cm.continuousAt.eventually local_,law u _ member] with v hv eq
  exact ⟨hv.1.comp cm.continuousAt,eq ▸ hv.2⟩

/-- A signed lift of the original spatial frame over the complete positive
source meridian, based at the original axes. The same forward section and
the same two pressure slopes are preserved when a witness is re-signed. -/
theorem source_screw_signed_lift {d : V} (f : BasedFrame d) (inj : Function.Injective d)
    (s t : Generator 0) {c : V} (m : PhysicalMeridian s c f.chart.base.coords)
    (S : C(Domain 0,AmbientGerm (meridianMark m (r:=0)))) (rep : screwForwardSection f s t m S) :
    ∃ U : C(Domain 0,Mat),
      (U =ᶠ[𝓝 (meridianBase m m.positive)] fun v=>f.axes (placed f.chart (meridianMark m v))) ∧
      ∀ u,∃ h : BasedFrame d,h.chart.base.coords=meridianMark m u ∧ forwardMatch h s t ∧
        forceSlope (placed h.chart) s h.chart.base.coords=forceSlope (placed f.chart) s f.chart.base.coords ∧
        forceSlope (inverseCoord h.chart) t h.point=forceSlope (inverseCoord f.chart) t f.point ∧
        S u∈graph (placed h.chart) univ ∧ U =ᶠ[𝓝 u] fun v=>h.axes (placed h.chart (meridianMark m v)) := by
  obtain ⟨start,sec_,each⟩ := rep
  obtain ⟨B,atlas⟩ := source_screw_frame_atlas (d:=d) (meridianMark_continuous m 0) S sec_
  let b := meridianBase m m.positive
  have orig := atlas b f (meridianMark_base m m.positive).symm start
  choose h mark motion fs bs gr using each
  obtain ⟨Q,base,read⟩ := global_ordered_frame inj B
    (fun u=>⟨_,atlas u (h u) (mark u) (gr u)⟩) b _ orig.self_of_nhds.2
  refine ⟨Q,local_signed_identity inj B _ Q (orig.mono fun _ a=>a.2) (Eventually.of_forall read)
    orig.self_of_nhds.1 Q.continuous.continuousAt base,?_⟩
  intro u
  have near := atlas u _ (mark u) (gr u)
  obtain ⟨j,eq⟩ := local_fixed_sign inj B _ Q (near.mono fun _ a=>a.2) (Eventually.of_forall read)
    near.self_of_nhds.1 Q.continuous.continuousAt
  exact ⟨resignFrame (h u) j,mark u,motion u,fs u,bs u,gr u,eq⟩

end
end Ericksen.Plane.CylinderModes
