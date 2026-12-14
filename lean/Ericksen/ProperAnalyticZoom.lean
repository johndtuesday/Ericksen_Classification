import Ericksen.ProperZoomVelocities
import Ericksen.TranslationBlowup

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior
/-- Physical proper matching on the normalized inverse germ, with the full linear increments in both rulers. -/
theorem proper_zoom_germ {d} (g : BasedFrame d) (pos : ∀ i, 0<d i) (inj : Function.Injective d)
    (nz : brackets g.state≠0) (s t : Generator 1)
    (matchG : ∀ᶠ x in 𝓝 g.chart.base.coords, fderiv ℝ (Ericksen.Phase.placed g.chart) x (s.field x)=
      t.field (Ericksen.Phase.placed g.chart x)) :
    ∀ᶠ x in 𝓝 (0:V), inverseDifferential d (g.readings x) (t.field g.point+g.scale • properIncrement t x)=
      s.field (inverseCoord g.chart g.point)+g.scale • properIncrement s (inverseProjection (g.readings x)) := by
  let D := fun x : V => g.point+g.scale • x
  let ψ := inverseCoord g.chart
  have del : g.scale≠0 := inv_ne_zero (norm_ne_zero_iff.mpr nz)
  have dc (x) : HasFDerivAt D (g.scale • ContinuousLinearMap.id ℝ V) x :=
    ((hasFDerivAt_id x).const_smul g.scale).const_add g.point
  have pull : Tendsto D (𝓝 0) (𝓝 g.point) := by simpa [D] using (dc 0).continuousAt.tendsto
  have tgt := g.chart.openTarget.mem_nhds (g.chart.mapsTo _ g.chart.hasBase)
  have push := inverse_proper_match g.chart s t matchG
  filter_upwards [g.scaled_cartesian_germ pos inj nz,pull.eventually push,pull.eventually tgt] with x law eq mem
  have dp := (g.chart.smoothInverse.contDiffAt (g.chart.openTarget.mem_nhds mem)).differentiableAt (by simp)
  let F := fun z => g.scale⁻¹ • (ψ (D z)-ψ g.point)
  have chart : inverseProjection ∘ g.readings=F := rfl
  have dl := ((dp.hasFDerivAt.comp x (dc x)).sub_const (ψ g.point)).const_smul g.scale⁻¹
  have dl' := inverseProjection.hasFDerivAt.comp x (derivative_of_spatialLaw law)
  have dEq : inverseDifferential d (g.readings x)=fderiv ℝ ψ (D x) := by
    have h := dl'.fderiv
    rw [chart] at h
    change fderiv ℝ F x=_ at h
    rw [show fderiv ℝ F x=_ from dl.fderiv] at h
    apply ContinuousLinearMap.ext; intro v
    change inverseProjection.comp (cartesianDifferential d (g.readings x)) v=_
    rw [← h]; simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,map_smul,smul_smul,inv_mul_cancel₀ del,one_smul]; rfl
  have pt : ψ (D x)=ψ g.point+g.scale • inverseProjection (g.readings x) := by
    change ψ (D x)=ψ g.point+g.scale • g.scale⁻¹ • (ψ (D x)-ψ g.point)
    rw [smul_smul,mul_inv_cancel₀ del,one_smul]; abel
  rw [dEq,← proper_zoom_velocity]
  change fderiv ℝ ψ (D x) (t.field (D x))=_
  rw [eq]; change s.field (ψ (D x))=_; rw [pt,proper_zoom_velocity]

/-- Continue the matching identity on the given analytic extension in normalized
Cartesian coordinates, retaining the physical base values and the scaled dilation and rotation terms. -/
theorem proper_zoom_on {d} {b : RulerBox d} {g : BasedFrame d} (a : AnalyticRulerExtension b g)
    (pos : ∀ i, 0<d i) (inj : Function.Injective d) (nz : brackets g.state≠0) (s t : Generator 1)
    (matchG : ∀ᶠ x in 𝓝 g.chart.base.coords, fderiv ℝ (Ericksen.Phase.placed g.chart) x (s.field x)=t.field (Ericksen.Phase.placed g.chart x)) :
    ∀ x∈b.domain, inverseDifferential d (a.map x) (t.field g.point+g.scale • properIncrement t x)=
      s.field (inverseCoord g.chart g.point)+g.scale • properIncrement s (inverseProjection (a.map x)) := by
  let v := fun x => t.field g.point+g.scale • properIncrement t x
  have cv (x) : AnalyticAt ℝ v x := analyticAt_const.add ((analyticAt_const (v := g.scale)).smul ((properIncrement t).analyticAt x))
  have lhs : AnalyticOnNhd ℝ (fun x => inverseDifferential d (a.map x) (v x)) b.domain := by
    intro x hx
    have split (x) : inverseDifferential d (a.map x) (v x)=
        ∑ i, v x i • inverseDifferential d (a.map x) (basisVector i) := by
      have ex : v x=∑ i, v x i • basisVector i := by ext j; simp [basisVector]
      conv_lhs => rw [ex,map_sum]; simp only [map_smul]
    simp_rw [split]
    exact Finset.univ.analyticAt_sum (fun i _ => (((ContinuousLinearMap.proj i : V →L[ℝ] ℝ).analyticAt _).comp (cv x)).smul
      ((inverseDifferential_analytic d _ _ trivial).comp (a.analytic x hx)))
  have rhs : AnalyticOnNhd ℝ (fun x => s.field (inverseCoord g.chart g.point)+g.scale • properIncrement s (inverseProjection (a.map x))) b.domain :=
    fun x hx => analyticAt_const.add ((analyticAt_const (v := g.scale)).smul (((properIncrement s).analyticAt _).comp ((inverseProjection.analyticAt _).comp (a.analytic x hx))))
  apply lhs.eqOn_of_preconnected_of_eventuallyEq rhs (convex_ball _ _).isPreconnected (mem_ball_self b.flow.time_pos)
  filter_upwards [a.agrees,proper_zoom_germ g pos inj nz s t matchG] with x e h; simpa only [e] using h


end
end Ericksen.Plane.Dilation
