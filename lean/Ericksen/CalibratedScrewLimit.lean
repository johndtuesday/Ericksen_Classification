import Ericksen.ScrewCylindricalReadings
import Ericksen.ScrewExteriorSequence
import Ericksen.ScrewLimitShearSpectrum

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix ScrewExterior

/-- On a pure cylinder the physically oriented cylindrical Gram is its signed
normalized strain matrix. Flipping the principal frame only reverses the
axial direction in the signed ruler, and the mixed axial entries are zero. -/
theorem cylinder_physical_gram {d : V} (m : RotationMark d) (c : MarkedCylinder m.frame.chart)
    {r : ℝ} (pr : 0<r) (speed : speedSq m.source m.frame.chart.base.coords=r^2*dot m.source.spin m.source.spin) :
    physicalScrewGram m.frame m.source r=cylindricalMatrix d (dot m.source.spin m.source.spin) (normMark m.frame m.target r) := by
  let f := m.frame
  let s := m.source
  let G := dot s.spin s.spin
  let B := screwBasis s (screwTangentialVelocity s f.chart.base.coords r)
  let C := cylindricalMatrix d G (normMark f m.target r)
  let σ := signedRulerVolume (radiusRulers f r 0).2.2.1
  let sign (i : Fin 3) := if i=2 then σ else 1
  have unit : σ^2=1 := signed_ruler_volume_sq _ (radius_ruler_mark f pr m.positive m.simple).2.1.2.2.1
  have pure : dot s.spin s.translation=0 := m.sourcePure
  have axes (i) : physicalDirections f s r i=sign i • B i := by
    fin_cases i <;> simp [physicalDirections,sourceMeridianDirection,sign,B,screwBasis,screwTangentialVelocity,screwAxialDrift,pure,σ]
  let M := physicalScrewGram f s r
  have entry (i j) : C i j=sign i*sign j*M i j := by
    have e := physical_strain_reading f s m.target pr m.positive m.simple m.motionMatch i j
    change C i j=dotProduct _ _ at e
    rw [axes,axes,map_smul,map_smul,smul_dotProduct,dotProduct_smul] at e
    change C i j=sign i*(sign j*M i j) at e
    rwa [mul_assoc]
  have invol (i) : sign i*sign i=1 := by
    by_cases h : i=2
    · simpa [sign,h,pow_two] using unit
    · simp [sign,h]
  have block : C=mixedStrainBlock (C 0 0) (C 1 1) (C 0 1) (c.E^2) :=
    measured_cylinder_strain_block f c s m.target pr m.sourceSpin m.sourcePure m.positive m.simple m.motionMatch speed
  change M=C
  ext i j
  calc
    M i j = sign i*sign j*(sign i*sign j*M i j) := by
      rw [show sign i*sign j*(sign i*sign j*M i j)=sign i*sign i*(sign j*sign j)*M i j by ring,invol,invol]; ring
    _ = sign i*sign j*C i j := by rw [entry i j]
    _ = C i j := by
      conv => lhs; arg 2; rw [block]
      conv => rhs; rw [block]
      fin_cases i <;> fin_cases j <;> simp [mixedStrainBlock,sign,←pow_two,unit]

/-- Every sequence of actual normalized screw readings converges along its
joint compactness subsequence to the actual oriented material Gram of that
same pure-rotation limit. Pitch drops out as inverse source radius tends to zero. -/
theorem screw_limit_gram_converges {d : V} {g : ℕ → BasedFrame d} {δ : ℕ → ℝ} {s t : Generator 0}
    {k l ρ : ℝ} (L : ScrewVelocityLimit g δ s t k l ρ) (pρ : 0<ρ) (far : Tendsto δ atTop atTop) :
    Tendsto (fun n=>physicalScrewGram (g (L.index n)) s (δ (L.index n))) atTop
      (𝓝 (physicalScrewGram L.mark.frame L.mark.source 1)) := by
  let m := L.mark
  have large := far.comp L.subsequence.tendsto_atTop
  have decay := (tendsto_inv_atTop_zero.comp large).smul_const (screwAxialDrift s)
  have vel : Tendsto (fun n=>screwTangentialVelocity s (g (L.index n)).chart.base.coords (δ (L.index n))) atTop
      (𝓝 m.source.translation) := by
    simpa only [screwTangentialVelocity,smul_sub,radiusGenerator,Function.comp_apply,zero_smul,sub_zero] using L.sourceVelocity.sub decay
  have rul : Tendsto (fun n=>(radiusRulers (g (L.index n)) (δ (L.index n)) 0).2.2.1) atTop
      (𝓝 ((radiusRulers m.frame 1 0).2.2.1)) := by
    rw [L.unitRulers]
    exact (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp (L.jets.at_mark pρ)
  have limit := (screw_gram_continuous d s).continuousAt.tendsto.comp (rul.prodMk_nhds vel)
  have reading (f : BasedFrame d) (a : Generator 0) (r : ℝ) :
      physicalScrewGram f a r=rulerDirectionalGram d (radiusRulers f r 0).2.2.1 (screwBasis a (screwTangentialVelocity a f.chart.base.coords r)) := by
    rw [columns_at_mark,←columns_at_mark f 1]
    exact actual_ruler_directional_gram f one_pos m.positive m.simple _
  have v : screwTangentialVelocity m.source m.frame.chart.base.coords 1=m.source.translation := by
    have origin : m.frame.chart.base.coords=0 := L.sourceOrigin
    simp [screwTangentialVelocity,screwAxialDrift,m.sourcePure,origin,Generator.field]
  have bas : screwBasis m.source m.source.translation=screwBasis s m.source.translation := by
    unfold screwBasis; rw [L.sourceSpin,L.sourceRotation]
  simp_rw [reading]; rw [v,bas]
  exact limit

/-- At bounded compatible-state dimension or zero forward pressure, the same subsequence has a
calibrated block limit. The original screw spins and both original pressures
select the candidate set, even when both pressures vanish. -/
theorem screw_limit_gram_candidate {d : V} {g : ℕ → BasedFrame d} {δ : ℕ → ℝ} {s t : Generator 0}
    {k l ρ : ℝ} (L : ScrewVelocityLimit g δ s t k l ρ) (pρ : 0<ρ) (far : Tendsto δ atTop atTop)
    (eligible : DimensionBound d ∨ k=0) :
    ∃ i,l= -(d i*k) ∧ Tendsto (fun n=>physicalScrewGram (g (L.index n)) s (δ (L.index n))) atTop
      (𝓝 (screwLimitBlock d (dot s.spin s.spin) (dot t.spin t.spin) k i)) := by
  let m := L.mark
  have cyl : Nonempty (MarkedCylinder m.frame.chart) := by
    rcases eligible with bound|zero
    · exact local_bounded_pure_rotation_cylinder m bound
    · obtain ⟨_,c,_⟩ := local_zero_forward_rotation_diagonal m (L.forwardSlope.trans zero)
      exact ⟨c⟩
  obtain ⟨c⟩ := cyl
  have speed : speedSq m.source m.frame.chart.base.coords=1^2*dot m.source.spin m.source.spin := by
    rw [L.sourceSpin,one_pow,one_mul]; exact L.unitSpeed
  have w : cylinderWitnessMark d (dot s.spin s.spin) (dot t.spin t.spin) k l (normMark m.frame m.target 1) :=
    ⟨m.frame,m.source,m.target,1,one_pos,m.sourceSpin,m.targetSpin,congrArg₂ dot L.sourceSpin L.sourceSpin,
      congrArg₂ dot L.targetSpin L.targetSpin,m.sourcePure,m.targetPure,m.motionMatch,L.sourceSpin ▸ speed,
      L.forwardSlope,L.inverseSlope,rfl,⟨c⟩⟩
  obtain ⟨i,eq,pressure⟩ := witnessed_screw_limit_block m.positive m.simple w
  have gram := cylinder_physical_gram m c one_pos speed
  rw [L.sourceSpin,eq] at gram
  exact ⟨i,pressure,gram ▸ screw_limit_gram_converges L pρ far⟩

end
end Ericksen.Plane.CylinderModes
