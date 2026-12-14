import Ericksen.MixedPrincipalSpin

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes KillingFlow

/-- The Cartesian Lie derivative evaluated on two fixed vectors is
continuous for a C³ placement and a Euclidean generator. -/
theorem axial_lie_reading_continuous {G : V → V} {x : V} (g : Generator 0) (u v : V)
    (reg : ContDiffAt ℝ 3 G x) :
    ContinuousAt (fun y=>along g.field (fun z=>Tilt.derivativeMetric G z u v) y+
      Tilt.derivativeMetric G y (g.rotation u) v+Tilt.derivativeMetric G y u (g.rotation v)) x := by
  have d (a : V) : ContDiffAt ℝ 2 (fun y=>fderiv ℝ G y a) x:=
    (reg.fderiv_right (m:=2) (by decide)).clm_apply contDiffAt_const
  have m (a b : V) : ContDiffAt ℝ 2 (fun y=>Tilt.derivativeMetric G y a b) x:=by
    change ContDiffAt ℝ 2 (fun y=>∑ i : Fin 3,(fderiv ℝ G y a) i*(fderiv ℝ G y b) i) x
    exact ContDiffAt.sum fun i _=>(contDiffAt_pi.mp (d a) i).mul (contDiffAt_pi.mp (d b) i)
  have z:=(m u v).fderiv_right (m:=1) (by decide)
  exact ((((z.differentiableAt le_rfl).clm_apply (similarity_field_derivative g x).differentiableAt).continuousAt).add (m _ _).continuousAt).add (m _ _).continuousAt

/-- A material Euclidean field that kills the pullback metric arbitrarily
near a point kills it at the point, including on the rotation axis. -/
theorem axial_killing_of_frequently {G : V → V} {x : V} (g : Generator 0) (reg : ContDiffAt ℝ 3 G x)
    (near : ∃ᶠ y in 𝓝 x,Tilt.kills (Tilt.derivativeMetric G) g.field y) :
    Tilt.kills (Tilt.derivativeMetric G) g.field x := by
  have dg (y : V) : fderiv ℝ g.field y=g.rotation:=by simpa using (similarity_field_derivative g y).fderiv
  intro u v
  rw [dg]
  by_contra nz
  obtain ⟨y,h,n⟩:=(near.and_eventually ((axial_lie_reading_continuous g u v reg).eventually_ne nz)).exists
  exact n (by simpa only [dg] using h u v)

/-- A mixed pair with an axisymmetric squared radius preserves the metric
at every point of a neighborhood. Nonprincipal points are forced arbitrarily
near each point by the physical gradient identity and positive spectrum. -/
theorem mixed_axial_killing_everywhere {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i)
    (Y : Generator 1) (p q : V) (cen : Y.field q=0) (spin : Y.spin≠0)
    (eu : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (Y.field y)=placed f.chart y-p)
    (ax : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (fun z=>dot (placed f.chart z-p) (placed f.chart z-p)) y ((sphereRotation q Y.spin).field y)=0) :
    ∀ᶠ y in 𝓝 f.chart.base.coords,Tilt.kills (Tilt.derivativeMetric (placed f.chart)) (sphereRotation q Y.spin).field y := by
  let G:=placed f.chart;let T:=pullMetric G
  obtain ⟨A,spec⟩:=mixed_material_spectral_germ f pos
  have meta:=rank_material_invariants f
  have pair:=based_material_trace_pair f
  have here : ∀ᶠ y in 𝓝 f.chart.base.coords,(¬∃ a : ℝ,(T y).mulVec (Y.field y)=a • Y.field y) →
      Tilt.kills (Tilt.derivativeMetric G) (sphereRotation q Y.spin).field y := by
    filter_upwards [eventually_eventually_nhds.mpr meta,eventually_eventually_nhds.mpr pair,
      eventually_eventually_nhds.mpr eu,eventually_eventually_nhds.mpr ax] with y m tp e az
    intro np
    apply (mixed_metric_killing_germ Y y p q cen m.self_of_nhds.1 _ e np az).self_of_nhds
    exact (tp.and m).mono fun z h=>⟨h.1.trans tp.self_of_nhds.symm,h.2.2.1.trans m.self_of_nhds.2.1.symm⟩
  filter_upwards [eventually_eventually_nhds.mpr spec,meta,eventually_eventually_nhds.mpr eu,
    eventually_eventually_nhds.mpr here] with x sp m e h
  have freq:=mixed_frequently_nonprincipal A Y p x pos spin sp (Filter.EventuallyEq.rfl) (m.1.of_le (by decide)) e
  apply axial_killing_of_frequently _ m.1
  exact (freq.and_eventually h).mono fun _ a=>a.2 a.1

/-- A single Euclidean generator matches the actual axial rotation on an
entire physical neighborhood, including a principal or central initial
mark. No dimension bound, simplicity premise or off-axis condition is used. -/
theorem mixed_axial_development {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i)
    (Y : Generator 1) (p q : V) (cen : Y.field q=0) (spin : Y.spin≠0)
    (eu : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) y (Y.field y)=placed f.chart y-p)
    (ax : ∀ᶠ y in 𝓝 f.chart.base.coords,fderiv ℝ (fun z=>dot (placed f.chart z-p) (placed f.chart z-p)) y ((sphereRotation q Y.spin).field y)=0) :
    ∃ Z : Generator 0,forwardMatch f (sphereRotation q Y.spin) Z := by
  apply develop_local_metric_killing f.chart (sphereRotation q Y.spin).field
  exact (mixed_axial_killing_everywhere f pos Y p q cen spin eu ax).mono fun y h=>⟨(similarity_field_derivative _ _).differentiableAt,h⟩

end
end Ericksen.Plane.Dilation
