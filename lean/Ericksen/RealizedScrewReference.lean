import Ericksen.TargetScrewThirdJet
import Ericksen.PitchedExteriorObservations

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix ScrewExterior Compatibility

/-- The material third jet of a measured pure unit-radius cylinder equals
the reference jet built solely from its center tensor. -/
theorem pure_cylinder_reference_jet {d : V} (m : RotationMark d) (C : MarkedCylinder m.frame.chart)
    (unit : speedSq m.source m.frame.chart.base.coords=dot m.source.spin m.source.spin) :
    readCartesianState d (dot m.source.spin m.source.spin) (normMark m.frame m.target 1)=
      unitScrewThirdJet (physicalScrewGram m.frame m.source 1) := by
  let G := dot m.source.spin m.source.spin
  let x := normMark m.frame m.target 1
  obtain ⟨q,axis,_,profile⟩ := angular_speed_profile m.source m.sourceSpin
  have Gne : G≠0 := fun h=>m.sourceSpin (dotProduct_self_eq_zero.mp h)
  have rad : orbitRadiusSq m.source q m.frame.chart.base.coords=(1:ℝ)^2 := by
    have e := profile m.frame.chart.base.coords
    rw [unit] at e
    simpa [pitchSquare,m.sourcePure,show dot m.source.spin m.source.spin≠0 from Gne] using e.symm
  have zero : screwStateMark m.frame m.source m.target 1=Sum.elim x (fun _=>0) := by
    funext i; cases i with
    | inl i => rfl
    | inr i => fin_cases i <;> simp [screwStateMark,screwPitchPair,screwSignedPitch,m.sourcePure,m.targetPure]
  have initial : screwMaterialInitial G 1 (Sum.elim x (fun _=>0))=materialInitial G x := by
    refine Prod.ext rfl ?_; apply congrArg Matrix.transpose
    ext a i; fin_cases a <;> simp [screwDirectorReading,correctPitchRows,directionMatrix]
  apply sub_eq_zero.mp; apply third_jet_zero_of_probes
  intro a b c i j
  rw [map_sub,sub_eq_zero,unit_screw_jet_probe]
  have mark := physical_screw_jet_probe m.frame m.positive m.simple m.source m.target m.sourceSpin m.motionMatch
    axis zero_lt_one rad a b c i j
  rw [zero] at mark
  change wordProbe _ _ _ _ _ (cartesianStrainJet d (screwMaterialInitial G 1 (Sum.elim x (fun _=>0))))=_ at mark
  rw [initial] at mark
  apply mark.trans
  simpa only [physicalScrewWord,one_pow,one_mul,screwTangentialVelocity,screwAxialDrift,m.sourcePure,
    zero_div,zero_smul,sub_zero,inv_one,one_smul] using cylinder_fixed_cartesian_words m C unit _ i j

/-- On each calibrated target exterior the explicit unit-cylinder third jet
is the jet of an actual pure state at the original two spin magnitudes and
pressure slopes. This supplies a physical reference for the signed decoder. -/
theorem target_reference_jet_realized {d : V} {f : BasedFrame d} (pos : ∀ i,0<d i) (bound : DimensionBound d)
    {s t : Generator 0} (ss : s.spin≠0) (ts : t.spin≠0) {q : V} {m : PhysicalMeridian t q f.point}
    (axis : t.rotation (t.field q)=0) (A : PhysicalScrewTail f s t m m.positive)
    {P₀ : Mat} (jets : UniformPhysicalScrewJets A P₀) :
    ∃ v,v∈actualLocus d (dot s.spin s.spin) (dot t.spin t.spin) (forceSlope (placed f.chart) s f.chart.base.coords)
      (forceSlope (inverseCoord f.chart) t f.point) ∧
      readCartesianState d (dot s.spin s.spin) v=unitScrewThirdJet P₀ := by
  let u : ℕ → Domain 0 := fun n=>⟨![(n:ℝ)+1,0],by change 0<(n:ℝ)+1; positivity⟩
  have far : Tendsto (fun n=>(u n).val 0) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  choose h hw using fun n=>exterior_witness_exists f s t m A.sectionMap A.over A.physical (u n)
  let δ := fun n=>Real.sqrt (orbitRadiusSq s A.sourceCenter (h n).chart.base.coords)
  obtain ⟨esc,_,_,_⟩ := escaping_source_radii pos s t ss ts axis A.center m u h
    (fun n=>(hw n).1) (fun n=>(hw n).2.1) far
  obtain ⟨L⟩ := A.extract u h hw far
  have cv := screw_limit_gram_converges L A.positive esc
  have pinned : physicalScrewGram L.mark.frame L.mark.source 1=P₀ := by
    ext i j
    apply tendsto_nhds_unique (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp cv i) j)
    apply Metric.tendsto_nhds.mpr; intro ε pe
    obtain ⟨B,test⟩ := jets 0 ε pe
    filter_upwards [(far.comp L.subsequence.tendsto_atTop).eventually_gt_atTop B] with n above
    have lim := test _ _ (hw (L.index n)) (lt_of_lt_of_le above (le_max_left ..)) [] (by decide) i j
    simpa only [(screw_empty_word_reading _ _ _ P₀ i j).1,(screw_empty_word_reading f s 1 P₀ i j).2] using lim
  obtain ⟨C⟩ := local_bounded_pure_rotation_cylinder L.mark bound
  refine ⟨normMark L.mark.frame L.mark.target 1,
    ⟨L.mark.frame,L.mark.source,L.mark.target,1,zero_lt_one,L.mark.sourceSpin,L.mark.targetSpin,by rw [L.sourceSpin],
      by rw [L.targetSpin],L.mark.sourcePure,L.mark.targetPure,L.mark.motionMatch,by simpa only [one_pow,one_mul] using L.unitSpeed,
      L.forwardSlope,L.inverseSlope,rfl⟩,?_⟩
  rw [←pinned,←L.sourceSpin]
  exact pure_cylinder_reference_jet L.mark C (by rw [L.sourceSpin];exact L.unitSpeed)

end
end Ericksen.Plane.CylinderModes
