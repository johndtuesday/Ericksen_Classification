import Ericksen.PitchedMeasuredExterior
import Ericksen.ExteriorSignedLift
import Ericksen.PhysicalForwardMeridian

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix ScrewExterior Compatibility AmbientGerm

/-- Agreement of two forward placements on a Cartesian germ gives agreement of
their inverses near the common image. The source point may be anywhere inside
the two chart domains. -/
theorem inverse_germ_from_forward_overlap (a b : Chart) {x : V} (hx : x∈a.source)
    (hb : x∈b.source) (eq : placed a =ᶠ[𝓝 x] placed b) :
    inverseCoord a =ᶠ[𝓝 (placed a x)] inverseCoord b := by
  have base : inverseCoord a (placed a x)=x := congrArg Material.coords (a.leftInv _ hx)
  have mem := a.mapsTo _ hx
  have near : Tendsto (inverseCoord a) (𝓝 (placed a x)) (𝓝 x) :=
    by
      have ct := ((a.smoothInverse.contDiffAt (a.openTarget.mem_nhds mem)).continuousAt :
      ContinuousAt (inverseCoord a) (placed a x)).tendsto
      change Tendsto (inverseCoord a) (𝓝 (placed a x)) (𝓝 (inverseCoord a (placed a x))) at ct
      simpa only [base] using ct
  filter_upwards [a.openTarget.mem_nhds mem,near.eventually (b.openSource.mem_nhds hb),near.eventually eq] with y hy by_ same
  have image : placed b (inverseCoord a y)=y := same.symm.trans (congrArg Current.coords (a.rightInv _ hy))
  exact (congrArg Material.coords (b.leftInv _ by_)).symm.trans (congrArg (inverseCoord b) image)

/-- A common inverse germ and order-zero signed axes identify both principal
state jets and all three rigid velocity readings in the full target germ. -/
theorem screw_readings_of_signed_overlap {d : V} (inj : Function.Injective d) (a b : BasedFrame d)
    (t : Generator 0) {y : V}
    (sa : spectralGerm d (inverseStrain (inverseCoord a.chart)) a.axes y)
    (sb : spectralGerm d (inverseStrain (inverseCoord b.chart)) b.axes y)
    (inv : inverseCoord a.chart =ᶠ[𝓝 y] inverseCoord b.chart) (mark : a.axes y=b.axes y) :
    chartMeridianState a =ᶠ[𝓝 y] chartMeridianState b ∧
    chartMeridianVelocity a t =ᶠ[𝓝 y] chartMeridianVelocity b t := by
  have strain : inverseStrain (inverseCoord a.chart) =ᶠ[𝓝 y] inverseStrain (inverseCoord b.chart) := by
    filter_upwards [inv.fderiv (𝕜:=ℝ)] with z deriv
    have J : jac (inverseCoord a.chart) z=jac (inverseCoord b.chart) z := by unfold jac; rw [deriv]
    simp only [inverseStrain,J]
  have shared : spectralGerm d (inverseStrain (inverseCoord a.chart)) b.axes y := by
    filter_upwards [strain,sb] with z e h
    exact ⟨h.1,e.trans h.2.1,h.2.2⟩
  have axes := axes_germ_of_mark inj sa shared mark
  refine ⟨signed_state_germ axes,axes.mono fun x h=>?_⟩
  have vec (i) : eigenFrame d a.axes i x=eigenFrame d b.axes i x := by funext j; simp [eigenFrame,h]
  simp only [chartMeridianVelocity,vec]

/-- The normalized 22 coordinates of a physical chart can also be read at
an interior source point using its Cartesian placement, axes and a length unit. -/
def screwSourceReading {d : V} (h : BasedFrame d) (s t : Generator 0) (r : ℝ) (x : V) :
    AugmentedIndex ⊕ Fin 2 → ℝ :=
  let y := placed h.chart x
  Sum.elim (Sum.elim (dilation r (chartMeridianState h y)) (fun i=>chartMeridianVelocity h t y i/r))
    (fun i=>screwPitchPair s t i/r)

/-- The source-point reading coincides with the normalized mark of the same
frame in every length unit. -/
theorem screw_source_reading_mark {d : V} (h : BasedFrame d) (s t : Generator 0) (r : ℝ) :
    screwSourceReading h s t r h.chart.base.coords=screwStateMark h s t r := rfl

/-- A full forward Cartesian germ and the signed axes at its image determine
all 22 entries, simultaneously in every length unit at this source point. -/
theorem screw_source_overlap {d : V} (inj : Function.Injective d) (a b : BasedFrame d)
    (s t : Generator 0) {x : V} (ha : x∈a.chart.source) (hb : x∈b.chart.source)
    (eq : placed a.chart =ᶠ[𝓝 x] placed b.chart)
    (sa : spectralGerm d (inverseStrain (inverseCoord a.chart)) a.axes (placed a.chart x))
    (sb : spectralGerm d (inverseStrain (inverseCoord b.chart)) b.axes (placed b.chart x))
    (axes : a.axes (placed a.chart x)=b.axes (placed b.chart x)) :
    ∀ r,screwSourceReading a s t r x=screwSourceReading b s t r x := by
  have v := eq.self_of_nhds
  rw [←v] at sb axes
  obtain ⟨st,vel⟩ := screw_readings_of_signed_overlap inj a b t sa sb
    (inverse_germ_from_forward_overlap _ _ ha hb eq) axes
  intro r
  simp only [screwSourceReading,←v,st.self_of_nhds,vel.self_of_nhds]

end
end Ericksen.Plane.CylinderModes
