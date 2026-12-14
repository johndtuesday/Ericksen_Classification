import Ericksen.PitchedMeasuredGerm
import Ericksen.PitchedExteriorTensor
import Ericksen.PitchedPhysicalStableChart
import Ericksen.StableReadbackCoordinates

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix ScrewExterior Compatibility
local notation "E₂₂" => (AugmentedIndex ⊕ Fin 2 → ℝ)

/-- Read the actual three-dimensional strain from the measured state band,
using the explicit corrected tensor, the source pose and the longitude.
The base radius and ruler orientation belong to the physical witness.
The co-moving axial label may vary on the full polar sector. -/
def screwSectorReading {d : V} {f : BasedFrame d} {s t : Generator 0} {q : V}
    {m : PhysicalMeridian t q f.point} (A : PhysicalScrewTail f s t m m.positive)
    (z : ℝ → ℝ → E₂₂) : Prop :=
  ∀ B : ℝ,∃ u h,ExteriorWitness f s t m A.sectionMap u h ∧
    ∃ (g : Motion) (p : V) (w : ℝ) (label : V → ℝ),
      0<p 0 ∧ B<p 0 ∧ g.act (F3.source p)=h.chart.base.coords ∧ s.spin=w • g.Q.mulVec (basisVector 2) ∧
      orbitRadiusSq s A.sourceCenter h.chart.base.coords=(p 0)^2 ∧
      ∀ᶠ a in 𝓝 p,pullMetric (placed h.chart) (g.act (F3.source a))=
        BlockStress.conjugate (g.Q*F3.rotation (a 1))
          (screwTensorReading d (dot s.spin s.spin) (signedRulerVolume (radiusRulers h (p 0) 0).2.2.1) (z (label a) (a 0)))

/-- The remaining sufficient data on a specified physical tail. They involve
a common signed band of measured germs, convergence to a stationary actual
mark, the seven tangent coefficients and a full-sector tensor reading.
No chart, radial decoder, or differential equation for the band is assumed. -/
def measuredScrewTail {d : V} {f : BasedFrame d} {s t : Generator 0}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) {q : V}
    {m : PhysicalMeridian t q f.point} (A : PhysicalScrewTail f s t m m.positive) : Prop :=
  let G := dot s.spin s.spin
  let H := dot t.spin t.spin
  let k := forceSlope (placed f.chart) s f.chart.base.coords
  let l := forceSlope (inverseCoord f.chart) t f.point
  ∃ (o : E₂₂) (z : ℝ → ℝ → E₂₂),o∈screwLocus d G H k l ∧
    ∃ rf : screwStateField d G 0 o=0,screwStateField d G 1 o=0 ∧
      screwTangentReading pos inj G H k l o rf ∧ coherentScrewBand d G H k l z ∧
      uniformRadialLimit univ z o ∧ screwSectorReading A z

set_option maxHeartbeats 3200000 in
/-- The geometric band and tangent hypotheses construct the exact Stage 2
chart, including canonical finite coordinates, both ODEs, trapping, and
Cartesian strain readback beyond any chosen radius. -/
theorem measured_screw_tail_reconstructs {d : V} {f : BasedFrame d} {s t : Generator 0}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) {q : V} {m : PhysicalMeridian t q f.point}
    (A : PhysicalScrewTail f s t m m.positive) (meas : measuredScrewTail pos inj A) :
    pitchedStableReadback A := by
  let G := dot s.spin s.spin
  let H := dot t.spin t.spin
  let k := forceSlope (placed f.chart) s f.chart.base.coords
  let l := forceSlope (inverseCoord f.chart) t f.point
  obtain ⟨o,z,mem,rf,zf,reading,coh,lim,sector⟩ := meas
  let S := screwLocus d G H k l
  let T := idealTangent S o
  obtain ⟨C⟩ := ideal_tangent_chart_exists S mem
  let L := (pitchedOperator pos inj G H k l o 0 rf).toContinuousLinearMap
  obtain ⟨F,Q,_,_,_,lift⟩ := pitched_locus_trapped_chart pos inj C rf reading
  let e := (Module.finBasis ℝ T).equivFunL
  let a := (Module.finBasis ℝ (slowSpace L)).equivFunL
  let b := (Module.finBasis ℝ (fastSpace L)).equivFunL
  obtain ⟨F',Q',lift'⟩ := resonant_lift_change_coordinates e a b Q lift
  let R := chartField C (screwStateField d G 0)
  let Z := chartField C (screwStateField d G 1)
  let v := fun j=>exteriorProjection C (z j)
  obtain ⟨hm,hr,ha⟩ := coherent_screw_band_equations pos inj coh
  obtain ⟨pv,pr⟩ := uniform_actual_projection (K:=univ) C lim (hm.mono fun r h j _=>h j) (hr.mono fun r h j _=>h j)
  have back := pr.mono fun r h j hj=>(h j hj).1
  have az := uniform_actual_axial_equation C back ha
  obtain ⟨reg,zero,_,_⟩ := pitched_chart_field_laws pos inj C 1 zf
  refine ⟨_,_,_,fun j r=>e (v j r),fun x=>e (R (e.symm x)),fun x=>e (Z (e.symm x)),F',Q',lift',?_,?_,?_,?_,?_,?_⟩
  · intro W hW; exact pv (e ⁻¹' W) ((e.continuous.tendsto' 0 0 (map_zero _)) hW)
  · filter_upwards [pr] with r h
    intro j
    simpa [v,R] using e.hasFDerivAt.comp_hasDerivAt r (h j (mem_univ j)).2
  · filter_upwards [az] with r h
    intro j _
    simpa [v,Z] using e.hasFDerivAt.comp_hasDerivAt j (h j (mem_univ j))
  · exact e.contDiff.contDiffAt.comp _ ((by simpa using reg.contDiffAt : ContDiffAt ℝ 1 Z (e.symm 0)).comp _ e.symm.contDiff.contDiffAt)
  · simp [Z,zero]
  · obtain ⟨D,above⟩ := eventually_atTop.mp back
    intro B
    obtain ⟨u,h,wit,g,p,w,label,p₀,far,mark,spin,_,law⟩ := sector (max B D)
    let σ := signedRulerVolume (radiusRulers h (p 0) 0).2.2.1
    let obs := fun (_ θ : ℝ) (x : Fin (Module.finrank ℝ T) → ℝ)=>
      BlockStress.conjugate (g.Q*F3.rotation θ) (screwTensorReading d G σ (chartParam C (e.symm x)))
    refine ⟨u,h,wit,g,p,w,label,obs,p₀,(le_max_left ..).trans_lt far,mark,spin,?_⟩
    have near := (continuousAt_apply (x:=p) (i:=(0:Fin 3))).eventually (lt_mem_nhds ((le_max_right ..).trans_lt far))
    filter_upwards [law,near] with u eq large
    change _ = BlockStress.conjugate _ (screwTensorReading d G σ (chartParam C (e.symm (e (v (label u) (u 0))))))
    rw [ContinuousLinearEquiv.symm_apply_apply,← above (u 0) large.le (label u) (mem_univ _)]
    exact eq

/-- Exact remaining sufficient implication from the original calibrated screw
tail to a coherent band of measured germs and its physical tangent reading. -/
def constructMeasuredScrewTail : Prop :=
  ∀ {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d), DimensionBound d →
    ∀ (s t : Generator 0),s.spin≠0 → t.spin≠0 → 0<pitchSquare s → 0<pitchSquare t → forwardMatch f s t →
    ∀ {q : V} (m : PhysicalMeridian t q f.point),t.rotation (t.field q)=0 →
    ∀ (A : PhysicalScrewTail f s t m m.positive) (j : Fin 3),
      let k := forceSlope (placed f.chart) s f.chart.base.coords
      let P := screwLimitBlock d (dot s.spin s.spin) (dot t.spin t.spin) k j
      forceSlope (inverseCoord f.chart) t f.point= -(d j*k) →
      UniformPhysicalScrewJets A P → Nonempty (ExteriorMaterialEigenframe d A.gramMap P) →
      measuredScrewTail pos inj A

/-- The measured physical construction implies the archived full stable
readback proposition for every calibrated pitch pair. -/
theorem measured_construction_yields_reconstruction (h : constructMeasuredScrewTail) : physicalPitchedReconstruction := by
  intro d f pos inj bound s t ss ts ps pt push q m ax A j k P slopes jets frame
  exact measured_screw_tail_reconstructs pos inj A (h f pos inj bound s t ss ts ps pt push m ax A j slopes jets frame)

end
end Ericksen.Plane.CylinderModes
