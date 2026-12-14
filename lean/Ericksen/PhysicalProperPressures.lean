import Ericksen.ProperPressureSlope

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- Inverting a chart interchanges the two matched velocities, with any
two rotation parts, on the original spatial neighborhood. -/
theorem inverse_proper_match (c : Chart) (D Y : Generator 1)
    (push : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (D.field x)=Y.field (placed c x)) :
    ∀ᶠ y in 𝓝 (placed c c.base.coords),fderiv ℝ (inverseCoord c) y (Y.field y)=D.field (inverseCoord c y) := by
  let G:=inverseCoord c
  have mem:=c.openTarget.mem_nhds (c.mapsTo _ c.hasBase)
  have tend:=(c.smoothInverse.contDiffAt mem).continuousAt.tendsto
  have left : G (placed c c.base.coords)=c.base.coords:=congrArg Material.coords (c.leftInv _ c.hasBase)
  change Tendsto G _ (𝓝 (G (placed c c.base.coords))) at tend;rw [left] at tend
  filter_upwards [mem,tend.eventually push] with y hy h
  have back : placed c (G y)=y:=congrArg Current.coords (c.rightInv _ hy)
  rw [back] at h
  rw [←h,←mat_action,←mat_action,mulVec_mulVec,mul_eq_one_comm.mp (chart_forward_inverse_matrix c hy),one_mulVec]

/-- Both original pressure works of a physical incompressible germ have
constant contraction with their respective unit-rate proper generators.
No spectral dimension or independence of pressures is assumed. -/
theorem paired_proper_pressure_constants (c : Chart) (inc : incompressible c) (D Y : Generator 1)
    (push : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (D.field x)=Y.field (placed c x)) :
    ∃ P S : V → ℝ,pressureBalances (pullMetric (placed c)) P c.base.coords ∧
      pressureBalances (pullMetric (inverseCoord c)) S (placed c c.base.coords) ∧
      ((fun x=>fderiv ℝ P x (D.field x)) =ᶠ[𝓝 c.base.coords] fun _=>fderiv ℝ P c.base.coords (D.field c.base.coords)) ∧
      ((fun y=>fderiv ℝ S y (Y.field y)) =ᶠ[𝓝 (placed c c.base.coords)] fun _=>fderiv ℝ S (placed c c.base.coords) (Y.field (placed c c.base.coords))) := by
  obtain ⟨P,S,fp,fs⟩:=metric_pressures_of_incompressible c inc
  exact ⟨P,S,fp,fs,proper_pressure_constant D Y _ _ ((c.smooth.contDiffAt (c.openSource.mem_nhds c.hasBase)).of_le (by decide)) push _ fp,
    proper_pressure_constant Y D _ _ ((c.smoothInverse.contDiffAt (c.openTarget.mem_nhds (c.mapsTo _ c.hasBase))).of_le (by decide)) (inverse_proper_match c D Y push) _ fs⟩

/-- The physical forward mixed radius has one Poisson source, twice the
sum of the marked forward pressure slope and the forward spectral trace. -/
theorem forward_mixed_poisson {d : V} (f : BasedFrame d) (Y D : Generator 1) (sd : D.spin=0)
    (push : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (Y.field x)=D.field (placed f.chart x)) :
    ∃ p q P,Y.field q=0 ∧ D.field p=0 ∧ pressureBalances (pullMetric (placed f.chart)) P f.chart.base.coords ∧
      ∀ᶠ x in 𝓝 f.chart.base.coords,let G:=placed f.chart;let Q:=fun y=>dot (G y-p) (G y-p)
        shearLaplacian Q x=2*(fderiv ℝ P f.chart.base.coords (Y.field f.chart.base.coords)+(diagonal d).trace) ∧
        ∀ᶠ t in 𝓝 (0:ℝ),Q (properRay Y q x t)=Real.exp (2*t)*Q x := by
  obtain ⟨p,q,P,yq,dp,bal,law⟩:=physical_forward_mixed_radius f Y D sd push
  have k:=proper_pressure_constant Y D _ _ ((f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds f.chart.hasBase)).of_le (by decide)) push P bal
  exact ⟨p,q,P,yq,dp,bal,(law.and k).mono fun z ⟨⟨a,b⟩,eq⟩=>⟨a.trans (congrArg (fun t=>2*(t+_)) eq),b⟩⟩

/-- The physical reciprocal mixed radius has one Poisson source, using
the marked inverse pressure slope and the fixed adjugate trace. -/
theorem inverse_mixed_poisson {d : V} (f : BasedFrame d) (D Y : Generator 1) (sd : D.spin=0)
    (push : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (D.field x)=Y.field (placed f.chart x)) :
    ∃ p q P,D.field p=0 ∧ Y.field q=0 ∧ pressureBalances (pullMetric (inverseCoord f.chart)) P f.point ∧
      ∀ᶠ x in 𝓝 f.point,let G:=inverseCoord f.chart;let Q:=fun y=>dot (G y-p) (G y-p)
        shearLaplacian Q x=2*(fderiv ℝ P f.point (Y.field f.point)+(diagonal d).adjugate.trace) ∧
        ∀ᶠ t in 𝓝 (0:ℝ),Q (properRay Y q x t)=Real.exp (2*t)*Q x := by
  obtain ⟨p,q,P,dp,yq,bal,law⟩:=physical_mixed_radius_current f D Y sd push
  have k:=proper_pressure_constant Y D _ _ ((f.chart.smoothInverse.contDiffAt (f.chart.openTarget.mem_nhds (f.chart.mapsTo _ f.chart.hasBase))).of_le (by decide))
    (inverse_proper_match f.chart D Y push) P bal
  exact ⟨p,q,P,dp,yq,bal,(law.and k).mono fun z ⟨⟨a,b⟩,eq⟩=>⟨a.trans (congrArg (fun t=>2*(t+_)) eq),b⟩⟩
end
end Ericksen.Plane.Dilation
