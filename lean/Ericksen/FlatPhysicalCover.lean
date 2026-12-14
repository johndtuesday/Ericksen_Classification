import Ericksen.CoverDiagonalCurvature
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame Ericksen.Plane Ericksen.Phase
open scoped ContDiff
noncomputable section

/-- A smooth local Cartesian development suffices to make every
curvature row of a positive analytic cover ruler vanish in the global
principal chart. The developing map is used only near zero. -/
theorem cover_curvature_from_local_development {S : ℝ × ℝ → Vec 6 × V}
    (an : ∀ p,AnalyticAt ℝ S p) (positive : ∀ p i,0<(S p).2 i) (γ : ℝ) (w : V) (weights : ∀ i,0<w i)
    (D : V → V) (germ : ∀ᶠ z in 𝓝 0,ContDiffAt ℝ ∞ D z ∧ ∀ u v,
      Tilt.derivativeMetric D z u v=principalCoverMetric S γ w z u v)
    (i j k l : Fin 3) (y : V) : coverCurvatureRow S γ w i j k l y=0 := by
  let P:=coverPrincipalChart
  let g:=coverMetricEntry S γ w
  have analyticG (a b z) : AnalyticAt ℝ (g a b) z := by
    change AnalyticAt ℝ (fun v : V=>if a=b then w a*(principalCoverSpeed S γ a (P v))^2 else 0) z
    by_cases h : a=b
    · simpa only [g,coverMetricEntry,if_pos h] using
        (analyticAt_const (v:=w a)).mul (((principal_cover_speed_analytic an γ a (P z)).comp (P.analyticAt z)).pow 2)
    · simp only [g,coverMetricEntry,if_neg h];exact analyticAt_const
  have nz (a z) : g a a z≠0 := by
    rw [show g a a z=_ from if_pos (rfl : a=a)]
    exact mul_ne_zero (weights a).ne' (pow_ne_zero 2 (mul_pos (Real.exp_pos _) (positive _ _)).ne')
  have mapped : Tendsto P (𝓝 0) (𝓝 0) := by simpa only [map_zero] using P.continuous.continuousAt (x:=0) |>.tendsto
  apply analytic_diagonal_curvature_zero g (D ∘ P) analyticG nz (fun a b z h=>if_neg h) _ i j k l y
  filter_upwards [mapped.eventually germ] with z h
  refine ⟨h.1.comp z P.contDiff.contDiffAt,fun a b=>?_⟩
  change Tilt.derivativeMetric (D ∘ P) z (basisVector a) (basisVector b)=_
  have pull : Tilt.derivativeMetric (D ∘ P) z (basisVector a) (basisVector b)=
      Tilt.derivativeMetric D (P z) (P (basisVector a)) (P (basisVector b)) := by
    simp only [Tilt.derivativeMetric,fderiv_comp z (h.1.differentiableAt (by decide)) P.differentiableAt,
      P.fderiv,ContinuousLinearMap.comp_apply]
  exact pull.trans ((h.2 _ _).trans (cover_metric_entry_pullback S γ w a b z))

/-- The two positive physical rulers from §F.3.5 are flat on all of the
three-parameter cover. All four-index lowered curvature components are
zero at every point of its global principal coordinate chart, for both
weight systems. This conclusion requires no charge or uniform ratio
hypothesis. -/
theorem physical_global_cover_flatness {d : V} {f : BasedFrame d} {F J : Chart}
    {L : Fin 3 → V → ℝ} {X : V → V} {γ : ℝ} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X γ y)
    (initial : ∀ i,0<netSpeed L X i F.base.coords) (i j k l : Fin 3) (y : V) :
    let S:=workParameterPlane pos inj γ (physicalWorkLift L X F.base.coords)
    coverCurvatureRow S γ (fun _=>1) i j k l y=0 ∧ coverCurvatureRow S γ (fun a=>(d a)⁻¹) i j k l y=0 := by
  have localDev:=physical_cover_local_developments pos inj net law
  have positive:=physical_work_plane_positive pos inj net law initial
  have an:=work_parameter_plane_analytic pos inj γ (physicalWorkLift L X F.base.coords)
  exact ⟨cover_curvature_from_local_development an positive γ _ (fun _=>zero_lt_one) _
    (localDev.mono fun _ h=>⟨h.1,fun u v=>(h.2.2 u v).1⟩) i j k l y,
    cover_curvature_from_local_development an positive γ _ (fun a=>inv_pos.mpr (pos a)) _
    (localDev.mono fun _ h=>⟨h.2.1,fun u v=>(h.2.2 u v).2⟩) i j k l y⟩
end
end Ericksen.OneTwist
