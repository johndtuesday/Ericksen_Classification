import Ericksen.PhysicalDevelopingJets
import Ericksen.RadialDevelopingSystem
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Phase
open scoped ContDiff
noncomputable section

/-- A smooth Cartesian development germ of a globally analytic, nondegenerate
diagonal metric extends as a real analytic map of the whole coordinate space.
Its measured position and all initial frame columns are used as initial data. -/
theorem global_diagonal_development_germ {g : Fin 3 → Fin 3 → V → ℝ} {D : V → V}
    (an : ∀ i j x,AnalyticAt ℝ (g i j) x) (nz : ∀ i x,g i i x≠0) (diag : ∀ i j x,i≠j → g i j x=0)
    (germ : ∀ᶠ x in 𝓝 0,ContDiffAt ℝ ∞ D x ∧ ∀ i j,metricEntry D i j x=g i j x) :
    ∃ G : V → V,(∀ x,AnalyticAt ℝ G x) ∧ G =ᶠ[𝓝 0] D := by
  let T:=developingSystem g
  let A : C(V × V,(V × (Fin 3 → V)) →L[ℝ] (V × (Fin 3 → V))):=
    ⟨T,continuous_iff_continuousAt.mpr fun p=>(developing_system_analytic an nz p).continuousAt⟩
  obtain ⟨analytic,agree⟩:=analytic_extension_of_linear_germ A (developing_system_analytic an nz)
    (developingJet D) (measured_developing_jet_law nz diag germ)
  exact ⟨fun x=>(radialEndpoint A (developingJet D 0) x).1,fun x=>analyticAt_fst.comp (analytic x),
    agree.mono fun x h=>congrArg Prod.fst h⟩

/-- Each scalar entry of the pullback by an analytic Cartesian map is
analytic for arbitrary fixed tangent tests. -/
theorem analytic_derivative_metric {G : V → V} {x : V} (an : AnalyticAt ℝ G x) (u v : V) :
    AnalyticAt ℝ (fun z=>Tilt.derivativeMetric G z u v) x := by
  have a (w : V): AnalyticAt ℝ (fun z=>fderiv ℝ G z w) x :=
    ((ContinuousLinearMap.apply ℝ V w).analyticAt _).comp an.fderiv
  exact Finset.univ.analyticAt_sum fun i _=>(analyticAt_pi_iff.mp (a u) i).mul (analyticAt_pi_iff.mp (a v) i)

/-- A positive analytic cover ruler with one smooth physical development
germ has a global analytic Euclidean development realizing that exact germ. -/
theorem global_cover_development {S : ℝ × ℝ → Vec 6 × V} (an : ∀ p,AnalyticAt ℝ S p)
    (positive : ∀ p i,0<(S p).2 i) (γ : ℝ) (w : V) (weights : ∀ i,0<w i)
    (D : V → V) (germ : ∀ᶠ z in 𝓝 0,ContDiffAt ℝ ∞ D z ∧ ∀ u v,
      Tilt.derivativeMetric D z u v=principalCoverMetric S γ w z u v) :
    ∃ G : V → V,G =ᶠ[𝓝 0] D ∧ (∀ z,AnalyticAt ℝ G z) ∧ ∀ z u v,
      Tilt.derivativeMetric G z u v=principalCoverMetric S γ w z u v := by
  let P:=coverPrincipalChart
  let g:=coverMetricEntry S γ w
  have ag (i j z) : AnalyticAt ℝ (g i j) z := by
    change AnalyticAt ℝ (fun y : V=>if i=j then w i*(principalCoverSpeed S γ i (P y))^2 else 0) z
    by_cases h : i=j
    · simpa only [if_pos h] using analyticAt_const.mul (((principal_cover_speed_analytic an γ i (P z)).comp (P.analyticAt z)).pow 2)
    · simp only [if_neg h];exact analyticAt_const
  have nz (i z) : g i i z≠0 := by
    rw [show g i i z=_ from if_pos (rfl : i=i)]
    exact mul_ne_zero (weights i).ne' (pow_ne_zero _ (mul_pos (Real.exp_pos _) (positive _ _)).ne')
  have mapped : Tendsto P (𝓝 0) (𝓝 0) := by simpa only [map_zero] using P.continuous.continuousAt (x:=0) |>.tendsto
  have phys : ∀ᶠ y in 𝓝 0,ContDiffAt ℝ ∞ (D ∘ P) y ∧ ∀ i j,metricEntry (D ∘ P) i j y=g i j y := by
    filter_upwards [mapped.eventually germ] with y h
    refine ⟨h.1.comp y P.contDiff.contDiffAt,fun i j=>?_⟩
    change Tilt.derivativeMetric (D ∘ P) y (basisVector i) (basisVector j)=_
    have pull : Tilt.derivativeMetric (D ∘ P) y (basisVector i) (basisVector j)=
        Tilt.derivativeMetric D (P y) (P (basisVector i)) (P (basisVector j)) := by
      simp only [Tilt.derivativeMetric,fderiv_comp y (h.1.differentiableAt (by decide)) P.differentiableAt,
        P.fderiv,ContinuousLinearMap.comp_apply]
    exact pull.trans ((h.2 _ _).trans (cover_metric_entry_pullback S γ w i j y))
  obtain ⟨H,ah,eq⟩:=global_diagonal_development_germ ag nz (fun _ _ _ h=>if_neg h) phys
  let Q : V →L[ℝ] V:=ContinuousLinearMap.pi principalCoverRead
  let G:=H ∘ Q
  have aq : ∀ x,AnalyticAt ℝ G x:=fun x=>(ah _).comp (Q.analyticAt x)
  have tq : Tendsto Q (𝓝 0) (𝓝 0):=by simpa only [map_zero] using Q.continuous.continuousAt (x:=0) |>.tendsto
  have same : G =ᶠ[𝓝 0] D := (tq.eventually eq).mono fun x h=>h.trans (congrArg D (cover_principal_inverse x).2)
  refine ⟨G,same,aq,fun z u v=>?_⟩
  have h : (fun x=>Tilt.derivativeMetric G x u v) =ᶠ[𝓝 0] (fun x=>principalCoverMetric S γ w x u v) := by
    filter_upwards [same.fderiv (𝕜:=ℝ),germ] with x d reg
    exact (congrArg (fun A : V →L[ℝ] V=>dot (A u) (A v)) d).trans (reg.2 u v)
  exact congrFun (AnalyticOnNhd.eq_of_eventuallyEq (fun x _=>analytic_derivative_metric (aq x) u v)
    (fun x _=>principal_cover_metric_analytic an γ w u v x) h) z
end
end Ericksen.OneTwist
