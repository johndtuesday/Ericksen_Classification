import Ericksen.DevelopedPolarSlopes

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped ContDiff

/-- The two signed pressure equations use only the germ of a joint
placement at this label. The chart and its domain may vary with the label. -/
theorem pole_paired_rows_at {d : V} (f : BasedFrame d) (s t : OrbitSection) (Y D : Generator 1)
    (a : ℝ×ℝ) (x : P) (scale : t.scale=s.scale) (nz : s.scale≠0)
    (reg : ∀ y,ContDiffAt ℝ 2 s.position y ∧ ContDiffAt ℝ 2 t.position y)
    (source : physicalPoint s x=f.chart.base.coords) (target : physicalPoint t x=f.point)
    (pair : ∀ᶠ y in 𝓝 x,placed f.chart (physicalPoint s y)=physicalPoint t y)
    (data : (∀ᶠ y in 𝓝 f.chart.base.coords,properPressureData (placed f.chart) Y D a.1 (diagonal d).trace y) ∧
      ∀ᶠ y in 𝓝 f.point,properPressureData (inverseCoord f.chart) D Y a.2 (diagonal d).adjugate.trace y)
    (dens : ∀ᶠ y in 𝓝 x,(properOrbitReading Y s y).density y≠0 ∧ (properOrbitReading D t y).density y≠0) :
    properPlanarRow s t Y D s.scale a.1 (diagonal d).trace x ∧
    properPlanarRow t s D Y t.scale a.2 (diagonal d).adjugate.trace x := by
  have inv : ∀ᶠ y in 𝓝 x,inverseCoord f.chart (physicalPoint t y)=physicalPoint s y:=by
    have ct : ContinuousAt (physicalPoint s) x:=continuousAt_const.add ((reg x).1.continuousAt.const_smul _)
    have mem:=ct.eventually (source.symm ▸ f.chart.openSource.mem_nhds f.chart.hasBase)
    filter_upwards [pair,mem] with y hy hm;rw [←hy];exact congrArg Material.coords (f.chart.leftInv _ hm)
  have fsm:=f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds f.chart.hasBase)
  have img:=f.chart.mapsTo _ f.chart.hasBase
  have ism:=f.chart.smoothInverse.contDiffAt (f.chart.openTarget.mem_nhds img)
  have sg:=data.1.and (f.chart.openSource.mem_nhds f.chart.hasBase)
  have tg:=data.2.and (f.chart.openTarget.mem_nhds img)
  rw [←source] at fsm sg
  change ContDiffAt ℝ ∞ (inverseCoord f.chart) f.point at ism
  rw [←target] at ism tg
  have floors:=dens.mono fun y hy=>And.intro (proper_denominators hy.1) (proper_denominators hy.2)
  constructor
  · exact proper_physical_row s t Y D _ x _ _ scale nz
      (.of_forall fun y=>⟨(reg y).1,(reg y).2.differentiableAt (by decide)⟩) (fsm.of_le (by decide))
      (sg.mono fun y hy=>⟨(f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds hy.2)).differentiableAt (by simp),hy.1.1⟩)
      pair (floors.mono fun _ hy=>⟨hy.1.1,hy.2.1,hy.1.2⟩)
      (congrArg₂ (·+·) sg.self_of_nhds.1.2.1 sg.self_of_nhds.1.2.2)
  · exact proper_physical_row t s D Y _ x _ _ scale.symm (scale ▸ nz)
      (.of_forall fun y=>⟨(reg y).2,(reg y).1.differentiableAt (by decide)⟩) (ism.of_le (by decide))
      (tg.mono fun y hy=>⟨(f.chart.smoothInverse.contDiffAt (f.chart.openTarget.mem_nhds hy.2)).differentiableAt (by simp),hy.1.1⟩)
      inv (floors.mono fun _ hy=>⟨hy.2.1,hy.1.1,hy.2.2⟩)
      (congrArg₂ (·+·) tg.self_of_nhds.1.2.1 tg.self_of_nhds.1.2.2)

end
end Ericksen.Plane.Dilation
