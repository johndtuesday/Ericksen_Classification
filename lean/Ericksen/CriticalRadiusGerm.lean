import Ericksen.CriticalRadialSpectrum

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- If every nearby ray has critical radial reading, a single fixed
principal eigenvalue gives the squared-radius ratio on the full physical
neighborhood, even though the angular gradient frame is unavailable. -/
theorem zero_speed_fixed_ratio {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (p q : V)
    (hr : 0<coneRadius p f.chart.base.coords)
    (eu : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (y-p)=placed f.chart y-q)
    (crit : ∀ᶠ y in 𝓝 f.chart.base.coords,coneSpeed (pullMetric (placed f.chart)) p y=0) :
    ∃ i,∀ᶠ y in 𝓝 f.chart.base.coords,dot (placed f.chart y-q) (placed f.chart y-q)=d i*dot (y-p) (y-p) := by
  let F:=placed f.chart;let T:=pullMetric F;let x:=f.chart.base.coords
  obtain ⟨A,spec⟩:=Meridian.based_material_spectral_germ f pos
  have reg:=rank_material_invariants f
  have rad:=(cone_radial_regular p x hr).1.continuousAt.tendsto.eventually (eventually_gt_nhds hr)
  have labels : ∀ᶠ y in 𝓝 x,∃ i,d i=coneReading T p y:=by
    filter_upwards [spec,reg,crit,rad] with y s m z ry
    have eq : T y=BlockStress.conjugate (A y) (diagonal d):=by
      change (chartJac F y).transpose*chartJac F y=_
      rw [chartJac_eq (m.1.differentiableAt (by decide))];exact s.2.1
    have eig:=critical_radial_eigen T p y z
    rw [eq] at eig
    apply radial_eigenvalue_label _ _ _ _ s.1 _ eig
    intro bad
    have one:=(cone_radius_reconstruct p y ry).2
    rw [bad] at one;norm_num [dot] at one
  have c:=radial_reading_continuous T p x hr (fun i j=>(cone_pull_metric_regular reg.self_of_nhds.1 i j).continuousAt)
  have fixed:=finite_reading_germ (coneReading T p) d x c labels
  obtain ⟨i,hi⟩:=labels.self_of_nhds
  refine ⟨i,?_⟩
  filter_upwards [reg,rad,eu,fixed] with y m ry e h
  exact (centered_radial_ratio p q y ry (m.1.differentiableAt (by decide)) e).trans
    (congrArg (· * dot (y-p) (y-p)) (h.trans hi.symm))

/-- A varying squared-radius ratio at a positive-radius mark forces positive
angular speed arbitrarily nearby. The marked point itself may be critical. -/
theorem varying_radius_frequently_noncritical {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (p q : V)
    (hr : 0<coneRadius p f.chart.base.coords)
    (eu : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (y-p)=placed f.chart y-q)
    (vary : ∀ μ : ℝ,¬∀ᶠ y in 𝓝 f.chart.base.coords,dot (placed f.chart y-q) (placed f.chart y-q)=μ*dot (y-p) (y-p)) :
    ∃ᶠ y in 𝓝 f.chart.base.coords,0<coneSpeed (pullMetric (placed f.chart)) p y := by
  intro no
  obtain ⟨i,hi⟩:=zero_speed_fixed_ratio f pos p q hr eu (no.mono fun y h=>le_antisymm (le_of_not_gt h) (Real.sqrt_nonneg _))
  exact vary (d i) hi

end
end Ericksen.Plane.Dilation
