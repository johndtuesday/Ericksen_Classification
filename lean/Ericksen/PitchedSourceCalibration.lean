import Ericksen.PitchedExteriorSourceBand

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix ScrewExterior Compatibility
local notation "E₂₂" => (AugmentedIndex ⊕ Fin 2 → ℝ)

/-- Calibration still required on one of the available source meridians of
the based target exterior. The state band is the already constructed one.
Its full limit must be an actual mark with faithful tangent reading, and
the same band must read the strain on the posed sectors of that exterior. -/
def calibratedSourceBand {d : V} {f : BasedFrame d} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {s t : Generator 0} (ss : s.spin≠0) {q : V} {m : PhysicalMeridian t q f.point}
    (A : PhysicalScrewTail f s t m m.positive) : Prop :=
  let G := dot s.spin s.spin
  let H := dot t.spin t.spin
  let k := forceSlope (placed f.chart) s f.chart.base.coords
  let l := forceSlope (inverseCoord f.chart) t f.point
  ∃ u h,∃ hw : ExteriorWitness f s t m A.sectionMap u h,
    ∃ n : PhysicalMeridian s A.sourceCenter h.chart.base.coords,
    let z := canonicalScrewBand h pos inj s t ss A.center hw.2.1 n
    ∃ o : E₂₂,o∈screwLocus d G H k l ∧ uniformRadialLimit univ z o ∧
      (∀ rf : screwStateField d G 0 o=0,screwTangentReading pos inj G H k l o rf) ∧ screwSectorReading A z

/-- Calibration of the based band supplies the exact archived measured tail.
Uniform convergence proves both zeros used by the tangent and chart arguments. -/
theorem calibrated_source_gives_measured_tail {d : V} {f : BasedFrame d} (pos : ∀ i,0<d i)
    (inj : Function.Injective d) {s t : Generator 0} (ss : s.spin≠0) (ts : t.spin≠0)
    {q : V} {m : PhysicalMeridian t q f.point} (A : PhysicalScrewTail f s t m m.positive)
    (data : calibratedSourceBand pos inj ss A) : measuredScrewTail pos inj A := by
  obtain ⟨u,h,hw,n,o,mem,lim,tangent,sector⟩ := data
  let z := canonicalScrewBand h pos inj s t ss A.center hw.2.1 n
  have core := (canonical_screw_band_spec h pos inj s t ss A.center hw.2.1 n).1
  have band := based_screw_band_coherent core ss ts A.center
  have adjust := congrArg₂ (fun k l=>coherentScrewBand d (dot s.spin s.spin) (dot t.spin t.spin) k l z)
    hw.2.2.1 hw.2.2.2.1
  have settled := adjust.mp band
  obtain ⟨rad,ax⟩ := coherent_screw_limit_stationary pos inj settled lim
  exact ⟨o,z,mem,rad,ax,tangent rad,settled,lim,sector⟩

/-- Exact remaining sufficient implication under the archived calibrated
two-screw hypotheses at the original marked germ. -/
def constructSourceBandCalibration : Prop :=
  ∀ {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d), DimensionBound d →
    ∀ (s t : Generator 0) (ss : s.spin≠0),t.spin≠0 → 0<pitchSquare s → 0<pitchSquare t → forwardMatch f s t →
    ∀ {q : V} (m : PhysicalMeridian t q f.point),t.rotation (t.field q)=0 →
    ∀ (A : PhysicalScrewTail f s t m m.positive) (j : Fin 3),
      let k := forceSlope (placed f.chart) s f.chart.base.coords
      let P := screwLimitBlock d (dot s.spin s.spin) (dot t.spin t.spin) k j
      forceSlope (inverseCoord f.chart) t f.point= -(d j*k) →
      UniformPhysicalScrewJets A P → Nonempty (ExteriorMaterialEigenframe d A.gramMap P) →
      calibratedSourceBand pos inj ss A

/-- The source-band calibration implies the Stage 3 physical construction,
and hence the previously proved stable chart, exact patch and cylinder conclusions. -/
theorem source_calibration_yields_measured_construction (h : constructSourceBandCalibration) : constructMeasuredScrewTail := by
  intro d f pos inj bound s t ss ts ps pt push q m axis A j k P slopes jets frame
  exact calibrated_source_gives_measured_tail pos inj ss ts A (h f pos inj bound s t ss ts ps pt push m axis A j slopes jets frame)

end
end Ericksen.Plane.CylinderModes
