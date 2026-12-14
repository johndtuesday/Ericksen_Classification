import Ericksen.FiniteSignedCylinderCores
import Ericksen.ScrewVelocityLimit
import Ericksen.CalibratedScrewLimit

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Frame Cartesian Matrix Phase ScrewExterior Compatibility

/-- The velocity coordinates in the old normalized state can be read from
the spatial rulers at zero and the rescaled target generator. -/
theorem scaled_velocity_from_rulers {d : V} (f : BasedFrame d) (t : Generator 0) (r : ℝ) (i : Fin 3) :
    rulerCoords d (radiusRulers f r 0).2.1 (radiusGenerator t f.point r).translation i=
      chartMeridianVelocity f t f.point i/r := by
  simp [chartMeridianVelocity,rulerCoords,radiusRulers,chartReading,radiusGenerator,div_eq_mul_inv,
    Finset.mul_sum,←mul_assoc,mul_comm,mul_left_comm]

/-- The same subsequence that converges in ruler jets and normalized
velocities converges in every signed coordinate of the twenty-entry state. -/
theorem screw_limit_signed_mark {d : V} {g : ℕ → BasedFrame d} {r : ℕ → ℝ} {s t : Generator 0}
    {k l ρ : ℝ} (L : ScrewVelocityLimit g r s t k l ρ) (pr : 0<ρ) (posr : ∀ n,0<r n) :
    Tendsto (fun n=>normMark (g (L.index n)) t (r (L.index n))) atTop
      (𝓝 (normMark L.mark.frame L.mark.target 1)) := by
  have cv := L.jets.at_mark pr
  rw [←L.unitRulers] at cv
  apply tendsto_pi_nhds.mpr
  intro i
  cases i with
  | inl a =>
    have first := (continuous_fst.continuousAt.tendsto.comp cv)
    have eq := fun (f : BasedFrame d) (x : ℝ) (p : 0<x)=>(radius_ruler_mark f p L.mark.positive L.mark.simple).1
    change Tendsto (fun n=>dilation _ _ a) _ (𝓝 (dilation _ _ a))
    simpa only [Function.comp_apply,eq _ _ (posr _),eq _ _ one_pos] using tendsto_pi_nhds.mp first a
  | inr a =>
    let read (z : RulerData × V) := rulerCoords d z.1.2.1 z.2 a
    have reg : Continuous read := by unfold read rulerCoords; fun_prop
    have result := reg.continuousAt.tendsto.comp (cv.prodMk_nhds L.targetVelocity)
    have base : (radiusGenerator L.mark.target L.mark.frame.point 1).translation=L.mark.target.translation := by
      rw [L.spatialOrigin]; simp [radiusGenerator,Generator.field]
    change Tendsto (fun n=>chartMeridianVelocity _ _ _ a / _) _ (𝓝 (chartMeridianVelocity _ _ _ a / 1))
    simpa only [Function.comp_def,read,←base,scaled_velocity_from_rulers] using result

/-- The limiting signed state is physically realized at unit radius by a
pure cylinder and its full Cartesian jet has one of the calibrated blocks. -/
theorem screw_limit_signed_candidate {d : V} {g : ℕ → BasedFrame d} {r : ℕ → ℝ} {s t : Generator 0}
    {k l ρ : ℝ} (L : ScrewVelocityLimit g r s t k l ρ) (bound : DimensionBound d) :
    let v := normMark L.mark.frame L.mark.target 1
    let G := dot s.spin s.spin
    let H := dot t.spin t.spin
    cylinderWitnessMark d G H k l v ∧ ∃ i : Fin 3,l= -(d i*k) ∧
      readCartesianState d G v=unitScrewThirdJet (screwLimitBlock d G H k i) := by
  intro v G H
  obtain ⟨C⟩ := local_bounded_pure_rotation_cylinder L.mark bound
  have speed : speedSq L.mark.source L.mark.frame.chart.base.coords=1^2*dot L.mark.source.spin L.mark.source.spin := by
    rw [L.sourceSpin,one_pow,one_mul]; exact L.unitSpeed
  have w : cylinderWitnessMark d G H k l v := ⟨L.mark.frame,L.mark.source,L.mark.target,1,one_pos,
    L.mark.sourceSpin,L.mark.targetSpin,congrArg₂ dot L.sourceSpin L.sourceSpin,congrArg₂ dot L.targetSpin L.targetSpin,
    L.mark.sourcePure,L.mark.targetPure,L.mark.motionMatch,by simpa [G] using L.unitSpeed,L.forwardSlope,L.inverseSlope,rfl,⟨C⟩⟩
  obtain ⟨i,tensor,pressure⟩ := witnessed_screw_limit_block L.mark.positive L.mark.simple w
  have gram := cylinder_physical_gram L.mark C one_pos speed
  rw [L.sourceSpin] at gram
  have jet := pure_cylinder_reference_jet L.mark C (by simpa using speed)
  rw [L.sourceSpin,gram] at jet
  exact ⟨w,i,pressure,jet.trans (congrArg unitScrewThirdJet tensor)⟩

end
end Ericksen.Plane.CylinderModes
