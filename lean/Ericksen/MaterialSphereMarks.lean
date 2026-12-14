import Ericksen.MaterialPhysicalCurveTest
import Ericksen.CircleRegularity

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes KillingFlow

/-- Fixed rotating material band, generators, force readings and acceleration
bound. The band supplies compactness and excludes the material rotation axis. -/
structure MaterialCircleBand where
  material : Generator 1
  spatial : Generator 1
  sourceCenter : V
  source_zero : material.field sourceCenter=0
  band : Set V
  compact_band : IsCompact band
  off_axis : ∀ z∈band,material.rotation z≠0
  accelerationBound : ℝ
  forwardSlope : ℝ
  inverseSlope : ℝ

/-- Physical data for a marked unit-speed material curve: sphere tangency,
bounded acceleration, membership of the material band and the two measured
force slopes. Sphere tangency is imposed only at the mark; the radius may vary across marks. -/
structure MaterialCircleMark {d} (c : MaterialCircleBand) (f : BasedFrame d) (C : ℝ → V) : Prop where
  material_band : f.chart.base.coords-c.sourceCenter∈c.band
  matched : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (c.material.field x)=c.spatial.field (placed f.chart x)
  forward : dot (divergence (pullMetric (placed f.chart)) f.chart.base.coords) (c.material.field f.chart.base.coords)=c.forwardSlope
  inverse : dot (divergence (pullMetric (inverseCoord f.chart)) f.point) (c.spatial.field f.point)=c.inverseSlope
  based : C 0=f.chart.base.coords
  regular : ContDiffAt ℝ 2 C 0
  unit : dot (deriv C 0) (deriv C 0)=1
  tangent : dot (f.chart.base.coords-c.sourceCenter) (deriv C 0)=0
  acceleration : ‖deriv (deriv C) 0‖≤c.accelerationBound

/-- Compact material displacements and unit tangent velocities admit a joint
subsequence transverse to the limiting material generator. No spatial radius
and no bound on the length of a lifted angular label enter this extraction. -/
theorem material_sphere_subsequence {d} (c : MaterialCircleBand) (g : ℕ → BasedFrame d) (C : ℕ → ℝ → V)
    (ok : ∀ n,MaterialCircleMark c (g n) (C n)) :
    ∃ φ : ℕ → ℕ,StrictMono φ ∧ ∃ u v : V,
      Tendsto (fun n=>c.material.field (g (φ n)).chart.base.coords) atTop (𝓝 u) ∧
      Tendsto (fun n=>deriv (C (φ n)) 0) atTop (𝓝 v) ∧ ∀ a : ℝ,v≠a • u := by
  let x n:=(g n).chart.base.coords-c.sourceCenter;let w n:=deriv (C n) 0
  have mem n : (x n,w n)∈c.band ×ˢ {v : V | dot v v=1}:=⟨(ok n).material_band,(ok n).unit⟩
  obtain ⟨⟨z,v⟩,⟨hz,hv⟩,φ,mi,lim⟩:=(c.compact_band.prod (compact_spin_level 1)).tendsto_subseq mem
  have lz : Tendsto (fun n=>x (φ n)) atTop (𝓝 z):=continuous_fst.continuousAt.tendsto.comp lim
  have lv : Tendsto (fun n=>w (φ n)) atTop (𝓝 v):=continuous_snd.continuousAt.tendsto.comp lim
  have ct : Continuous (fun y : V×V=>dot y.1 y.2):=by unfold dot;fun_prop
  have ort : dot z v=0:=tendsto_nhds_unique (ct.continuousAt.tendsto.comp lim) (tendsto_const_nhds.congr fun n=>(ok (φ n)).tangent.symm)
  have zn : z≠0:=by intro e;exact c.off_axis z hz (by rw [e,map_zero])
  have vn : v≠0:=by intro e;change dot v v=1 at hv;rw [e] at hv;norm_num [dot] at hv
  exact ⟨φ,mi,_,v,((properIncrement c.material).continuous.continuousAt.tendsto.comp lz).congr
    (fun n=>(proper_center_increment _ _ _ c.source_zero).symm),lv,proper_sphere_transverse _ _ _ zn vn ort⟩

end
end Ericksen.Plane.Dilation
