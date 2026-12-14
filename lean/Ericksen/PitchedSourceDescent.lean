import Ericksen.PitchedSourceSigns
import Ericksen.PitchedMaterialMeridian

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix ScrewExterior Compatibility AmbientGerm

/-- On the common source meridian, the ambient Cartesian reading evaluated
at a variable radius equals the measured germ built from the marked chart. -/
theorem screw_source_reading_slice {d : V} (h : BasedFrame d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (s t : Generator 0) (ss : s.spin≠0) {c x : V}
    (axis : s.rotation (s.field c)=0) (m : PhysicalMeridian s c x) (p : P) (pr : 0<p 0)
    (point : h.chart.base.coords=m.atCoord (p 0) (p 1)) :
    measuredScrewGerm h s t p=fun y=>screwSourceReading h s t (y 0) (m.atCoord (y 0) (y 1)) := by
  funext y
  simp only [measuredScrewGerm,placedMeridianSlice,source_slice_on_physical_meridian h pos inj s ss axis m p pr point,
    screwSourceReading,realAugmentedPoint,rotationReading,Function.comp_apply]

/-- Descent of all 22 normalized measurements from the forward section and
the continuous choice of spatial signs. Any physical representative with
the prescribed signed axes at its mark reads the same germ near that label. -/
theorem measured_source_state_descent {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (s t : Generator 0) (ss : s.spin≠0) {c x : V} (axis : s.rotation (s.field c)=0)
    (m : PhysicalMeridian s c x) (S : C(Domain 0,AmbientGerm (meridianMark m (r:=0))))
    (sec_ : ∀ u,(S u).base=u) (U : C(Domain 0,Mat)) (h : Domain 0 → BasedFrame d)
    (pt : ∀ u,(h u).chart.base.coords=meridianMark m u) (gr : ∀ u,S u∈graph (placed (h u).chart) univ)
    (sign : ∀ u,U =ᶠ[𝓝 u] fun v=>(h u).axes (placed (h u).chart (meridianMark m v))) :
    ∃ X : P → (AugmentedIndex ⊕ Fin 2 → ℝ),∀ u (k : BasedFrame d),k.chart.base.coords=meridianMark m u →
      S u∈graph (placed k.chart) univ →
      U u=k.axes (placed k.chart (meridianMark m u)) →
      X =ᶠ[𝓝 u.val] measuredScrewGerm k s t u.val := by
  let z := fun u : Domain 0=>screwSourceReading (h u) s t (u.val 0) (meridianMark m u)
  obtain ⟨X,extend_⟩ := exterior_extend_germs z
  refine ⟨X,?_⟩
  intro u k mark member signedMark
  obtain ⟨B,atlas⟩ := source_screw_frame_atlas (d:=d) (meridianMark_continuous m 0) S sec_
  have globalSigns (v : Domain 0) : OrientedReading d (B v) (U v) := by
    rw [(sign v).self_of_nhds]; exact (atlas v (h v) (pt v) (gr v)).self_of_nhds.2
  have localSigns := atlas u k mark member
  have signed_ := local_signed_identity inj B _ U (localSigns.mono fun _ h=>h.2) (Eventually.of_forall globalSigns)
    localSigns.self_of_nhds.1 U.continuous.continuousAt signedMark
  apply extend_ u
  rw [screw_source_reading_slice k pos inj s t ss axis m u.val u.property mark]
  have graphNear := S.continuous.continuousAt (x:=u) |>.eventually ((graph_open _ isOpen_univ).mem_nhds member)
  have maps : Tendsto (meridianMark m (r:=0)) (𝓝 u) (𝓝 k.chart.base.coords) := by
    rw [mark]; exact (meridianMark_continuous m 0).continuousAt.tendsto
  have ct : ContinuousAt (placed k.chart) k.chart.base.coords :=
    (k.chart.smooth.contDiffAt (k.chart.openSource.mem_nhds k.chart.hasBase)).continuousAt
  have sp := maps.eventually (ct.eventually (nearby_inverse_spectral k))
  filter_upwards [graphNear,maps.eventually (k.chart.openSource.mem_nhds k.chart.hasBase),sp,signed_] with v gv src sv av
  have eq := Germ.coe_eq.mp ((gr v).2.symm.trans gv.2)
  rw [sec_] at eq
  have sh := (nearby_inverse_spectral (h v)).self_of_nhds
  change spectralGerm d _ _ (placed (h v).chart (h v).chart.base.coords) at sh
  rw [pt] at sh
  have own := (h v).chart.hasBase
  change (h v).chart.base.coords∈(h v).chart.source at own
  rw [pt] at own
  exact screw_source_overlap inj (h v) k s t own src eq sh sv ((sign v).self_of_nhds.symm.trans av) (v.val 0)

set_option maxHeartbeats 1800000 in
/-- A single actual forward section and its original marked signs produce
one based 22-coordinate measurement on the entire positive source half-plane.
Every interior germ agrees with an actual frame of the same generators and slopes. -/
theorem physical_source_measured_atlas {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (s t : Generator 0) (ss : s.spin≠0) {c : V} (axis : s.rotation (s.field c)=0)
    (motion : forwardMatch f s t) (m : PhysicalMeridian s c f.chart.base.coords) :
    ∃ (S : C(Domain 0,AmbientGerm (meridianMark m (r:=0)))) (U : C(Domain 0,Mat))
      (X : P → (AugmentedIndex ⊕ Fin 2 → ℝ)),screwForwardSection f s t m S ∧
      (X =ᶠ[𝓝 (![m.radius,0]:P)] measuredScrewGerm f s t ![m.radius,0]) ∧
      (∀ (u : Domain 0) (h : BasedFrame d),h.chart.base.coords=meridianMark m u → S u∈graph (placed h.chart) univ →
        U u=h.axes (placed h.chart (meridianMark m u)) →
        X =ᶠ[𝓝 u.val] measuredScrewGerm h s t u.val) ∧
      ∀ u : Domain 0,∃ h : BasedFrame d,h.chart.base.coords=meridianMark m u ∧ forwardMatch h s t ∧
        forceSlope (placed h.chart) s h.chart.base.coords=forceSlope (placed f.chart) s f.chart.base.coords ∧
        forceSlope (inverseCoord h.chart) t h.point=forceSlope (inverseCoord f.chart) t f.point ∧
        S u∈graph (placed h.chart) univ ∧ (U =ᶠ[𝓝 u] fun v=>h.axes (placed h.chart (meridianMark m v))) ∧
        X =ᶠ[𝓝 u.val] measuredScrewGerm h s t u.val := by
  obtain ⟨S,rep⟩ := physical_forward_screw_section f pos inj s t ss axis motion m
  obtain ⟨U,start,each⟩ := source_screw_signed_lift f inj s t m S rep
  choose h pt match_ fs bs gr signs using each
  obtain ⟨X,read⟩ := measured_source_state_descent pos inj s t ss axis m S rep.2.1 U h pt gr signs
  let b := meridianBase m m.positive
  have home := read b f (meridianMark_base m m.positive).symm rep.1 start.self_of_nhds
  refine ⟨S,U,X,rep,home,read,?_⟩
  intro u
  exact ⟨h u,pt u,match_ u,fs u,bs u,gr u,signs u,read u (h u) (pt u) (gr u) (signs u).self_of_nhds⟩

end
end Ericksen.Plane.CylinderModes
