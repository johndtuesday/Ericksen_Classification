import Ericksen.PhysicalPolarSlice
import Ericksen.LongitudePlacementRecovery
import Ericksen.PosedDiagonalCylinder

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix OrbitPair Meridian ScrewExterior

/-- Each actual aligned germ has one analytic radius, height and real phase
on the entire open half-plane. Their placement agrees with the input germ
in all three variables and uses the actual ratio of the two angular rates. -/
theorem physical_rotation_quotient {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) {w v r : ℝ} (pw : 0<w) (nv : v≠0) (pr : 0<r)
    (mark : f.chart.base.coords=meridianEmbedding ![r,0]) (push : forwardMatch f (axisRotation w) (axisRotation v)) :
    ∃ R Z ψ : P → ℝ,AnalyticOnNhd ℝ R {y | 0<y 0} ∧ AnalyticOnNhd ℝ Z {y | 0<y 0} ∧
      AnalyticOnNhd ℝ ψ {y | 0<y 0} ∧ (∀ y : P,0<y 0 → 0<R y) ∧
      (placed f.chart ∘ F3.source =ᶠ[𝓝 (meridianEmbedding ![r,0])] quotientPlacement R Z ψ (v/w) v) := by
  obtain ⟨R,Z,ψ,aR,aZ,aψ,positive,slice⟩ := physical_global_polar_slice f pos inj pw nv pr mark push
  refine ⟨R,Z,ψ,aR,aZ,aψ,positive,matched_axis_quotient_agreement pw.ne' ?_ ?_ slice⟩
  · rw [←mark]
    filter_upwards [push,f.chart.openSource.mem_nhds f.chart.hasBase] with y eq hy
    exact ⟨(f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds hy)).differentiableAt (by norm_num),eq⟩
  · filter_upwards [(continuousAt_apply (x:=(![r,0]:P)) (i:=(0:Fin 2))).eventually (lt_mem_nhds pr)] with y hy
    exact ⟨(aR y hy).differentiableAt,(aZ y hy).differentiableAt,(aψ y hy).differentiableAt⟩

/-- From the original local pure pair alone, proper poses and a global analytic
quotient are available together, including the input material pressure reading. -/
theorem local_rotation_global_quotient {d : V} (m : RotationMark d) :
    ∃ (b : RotationPoses m) (R Z ψ : P → ℝ),AnalyticOnNhd ℝ R {y | 0<y 0} ∧
      AnalyticOnNhd ℝ Z {y | 0<y 0} ∧ AnalyticOnNhd ℝ ψ {y | 0<y 0} ∧
      (∀ y : P,0<y 0 → 0<R y) ∧
      (placed b.frame.chart ∘ F3.source =ᶠ[𝓝 (meridianEmbedding ![b.radius,0])] quotientPlacement R Z ψ (b.v/b.w) b.v) := by
  obtain ⟨b⟩ := rotation_poses_exist m
  exact ⟨b,physical_rotation_quotient b.frame m.positive m.simple b.sourceRate b.targetRate.ne' b.off b.base b.matched⟩

/-- Vanishing of the forward pressure slope alone gives a shear-free cylinder
on the specified chart, with its circumferential squared stretch in the original
spectrum. This implication has no compatible-state dimension hypothesis. -/
theorem local_zero_forward_rotation_diagonal {d : V} (m : RotationMark d)
    (zero : forceSlope (placed m.frame.chart) m.source m.frame.chart.base.coords=0) :
    ∃ (b : RotationPoses m) (c : MarkedCylinder m.frame.chart) (i : Fin 3),
      c.K=0 ∧ c.M=b.v/b.w ∧ c.R=1 ∧ (c.M*c.A)^2=d i := by
  obtain ⟨b,R,Z,ψ,aR,aZ,aψ,pr,agree⟩ := local_rotation_global_quotient m
  exact ⟨b,zero_pressure_posed_diagonal b aR aZ aψ (pr _ b.off) agree zero⟩

/-- The exact archived zero-pressure local cylinder obligation at every
positive simple spectrum. The inverse-zero assumption is redundant. -/
theorem local_zero_pressure_cylinder {d : V} (m : RotationMark d) (zero : ¬measuredSlope m) :
    Nonempty (MarkedCylinder m.frame.chart) := by
  obtain ⟨_,c,_⟩ := local_zero_forward_rotation_diagonal m (not_ne_iff.mp (fun e => zero (Or.inl e)))
  exact ⟨c⟩

/-- Every actual local off-axis matched pair of pure rotations is a regular
logarithmic cylinder on the original Cartesian chart under the fixed-spectrum
compatible-state dimension bound, for all forward and inverse pressure slopes. -/
theorem local_bounded_pure_rotation_cylinder {d : V} (m : RotationMark d) (bound : DimensionBound d) :
    Nonempty (MarkedCylinder m.frame.chart) := by
  exact (local_rotation_classification_at_bound bound).mpr (fun m => local_zero_pressure_cylinder m) m

/-- Under the fixed-spectrum bound all three principal twists vanish together
on a real neighborhood of a matched pure-rotation germ, for arbitrary pressures. -/
theorem bounded_rotation_all_twists_vanish {d : V} (m : RotationMark d) (bound : DimensionBound d) :
    ∀ᶠ y in 𝓝 m.frame.point,∀ i,principalTwist m.frame.axes i y=0 := by
  obtain ⟨c⟩ := local_bounded_pure_rotation_cylinder m bound
  exact listed_logCylinder_twists_germ m.frame m.simple c.listed

/-- Even without the compatible-state dimension bound, a zero source pressure
slope forces the inverse physical slope of the same pure pair to vanish. -/
theorem local_zero_forward_zero_inverse {d : V} (m : RotationMark d)
    (zero : forceSlope (placed m.frame.chart) m.source m.frame.chart.base.coords=0) :
    forceSlope (inverseCoord m.frame.chart) m.target m.frame.point=0 := by
  obtain ⟨_,c,_⟩ := local_zero_forward_rotation_diagonal m zero
  have slopes := marked_cylinder_slope_identity c m.frame.inc.1 m.source m.target m.motionMatch
  simpa only [zero,mul_zero,neg_zero] using slopes

end
end Ericksen.Plane.CylinderModes
