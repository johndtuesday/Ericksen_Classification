import Ericksen.ScrewGermReturn
import Ericksen.LocalAngularBlowdown

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Metric Local Frame Phase Cartesian ScrewExterior AmbientGerm

/-- For constant physical vectors, forward and inverse translation matching
are equivalent on the respective full Cartesian neighborhoods. -/
theorem forward_inverse_translation (c : Chart) (a b : V) :
    (∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x a=b) ↔
    ∀ᶠ y in 𝓝 (placed c c.base.coords),fderiv ℝ (inverseCoord c) y b=a := by
  have field (v z : V) : (KillingData.generator (0,v)).field z=v := by
    simp [KillingData.generator_field,KillingData.field]
  let s := KillingData.generator (0,a)
  let t := KillingData.generator (0,b)
  constructor
  · intro h
    simpa only [s,t,field] using inverse_push_germ c s t (by simpa only [s,t,field] using h)
  · intro h
    simpa only [s,t,field] using forward_push_of_inverse_germ c s t (by simpa only [s,t,field] using h)

/-- Material strain stationarity in any one actual ambient representative
of the based exterior yields an F5 germ on the original chart. The target
translation, and its analytic continuation, are conclusions. -/
theorem cylinder_of_exterior_stationary_representative {d : V} (f : BasedFrame d)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (s t : Generator 0)
    (ns : s.spin≠0) (push : forwardMatch f s t) {q : V} (m : PhysicalMeridian t q f.point)
    {r : ℝ} (base : r<m.radius) (S : C(Domain r,AmbientGerm (meridianMark m (r:=r))))
    (first : S (meridianBase m base)=sheet (inverseCoord f.chart) (meridianBase m base))
    (x : Domain r) (h : BasedFrame d) (point : h.point=meridianMark m (S x).base)
    (rep : S x∈graph (inverseCoord h.chart) univ)
    (patch : materialMetricStationary h.chart s.spin) : Nonempty (MarkedCylinder f.chart) := by
  obtain ⟨b,p⟩ := (material_stationary_iff_translation h pos inj _).mp patch
  apply cylinder_of_exterior_spin_translation f pos inj s t ns push m base S first x b
  apply (inverse_translation_rep _ _ _ _ rep.2).mpr
  rw [←point]
  exact (forward_inverse_translation _ _ _).mp p

/-- A physical chart at positive simple spectrum has one target ball on
which *every* constant inverse-derivative identity holding on any subgerm
returns to its original mark. The ball is chosen before both vectors. -/
theorem inverse_translation_return_ball {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) :
    ∃ r : ℝ,0<r ∧ ∀ y∈ball f.point r,∀ b a : V,
      (∀ᶠ z in 𝓝 y,fderiv ℝ (inverseCoord f.chart) z b=a) →
      ∀ᶠ z in 𝓝 f.point,fderiv ℝ (inverseCoord f.chart) z b=a := by
  have an := inverse_analytic_at_mark (isolated_both_rulers pos inj).1 pos inj f
  obtain ⟨r,pr,hB⟩ := Metric.mem_nhds_iff.mp an.eventually_analyticAt
  refine ⟨r,pr,fun y hy b a h => ?_⟩
  have reg : AnalyticOnNhd ℝ (fun z => fderiv ℝ (inverseCoord f.chart) z b) (ball f.point r) :=
    fun z hz => ((ContinuousLinearMap.apply ℝ V b).analyticAt _).comp (hB hz).fderiv
  exact Filter.mem_of_superset (ball_mem_nhds _ pr) fun _ hz =>
    reg.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v:=a)) (convex_ball _ _).isPreconnected hy h hz

/-- Even a marked point on the target screw axis can be reduced to a
nearby off-axis chart: cylinder agreement on this selected rebase returns
to the original chart with its given spin. -/
theorem off_axis_cylinder_returns {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (s t : Generator 0) (ns : s.spin≠0)
    (push : forwardMatch f s t) (q : V) :
    ∃ h : BasedFrame d,forwardMatch h s t ∧ foot t.spin (h.point-q)≠0 ∧
      forceSlope (placed h.chart) s h.chart.base.coords=forceSlope (placed f.chart) s f.chart.base.coords ∧
      forceSlope (inverseCoord h.chart) t h.point=forceSlope (inverseCoord f.chart) t f.point ∧
      (Nonempty (MarkedCylinder h.chart) → Nonempty (MarkedCylinder f.chart)) := by
  obtain ⟨r,pr,returns⟩ := inverse_translation_return_ball f pos inj
  let U := placed f.chart ⁻¹' ball f.point r
  have near : U∈𝓝 f.chart.base.coords :=
    (f.chart.smooth.contDiffAt (f.chart.openSource.mem_nhds f.chart.hasBase)).continuousAt.eventually (ball_mem_nhds f.point pr)
  obtain ⟨x,hx,h,mem,chart,_,pm,off,k,l⟩ := matched_angular_rebase_within f s t push
    ((matched_spin_zero_iff f pos inj s t push).not.mp ns) q U near
  refine ⟨h,pm,off,k,l,fun ⟨c⟩ => ?_⟩
  obtain ⟨b,tr⟩ := cylinder_translates_matched_spin h inj c s t pm
  have inv := (forward_inverse_translation h.chart s.spin b).mp tr
  rw [chart] at inv
  have back := returns _ mem b s.spin inv
  exact cylinder_of_transverse_translation f pos inj s t s.spin b push
    ((forward_inverse_translation _ _ _).mpr back) (fun e => ns (dotProduct_self_eq_zero.mp e))

end
end Ericksen.Plane.CylinderModes
