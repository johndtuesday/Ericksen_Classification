import Ericksen.GlobalCoverDevelopment
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame Ericksen.Phase
open scoped ContDiff
noncomputable section

/-- Both whole-cover Euclidean developments with fixed physical germs.
They are real analytic on all of three-space and induce their respective
rulers on every pair of tangent vectors there. -/
theorem physical_global_developments {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    {X : V → V} {γ : ℝ} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X γ y)
    (initial : ∀ i,0<netSpeed L X i F.base.coords) :
    let o:=F.base.coords
    let C:=materialCoverMap o (X o) (fun i=>netAxisRate L X γ i o)
    let S:=workParameterPlane pos inj γ (physicalWorkLift L X o)
    ∃ A B : V → V,A =ᶠ[𝓝 0] (placed F ∘ C) ∧ B =ᶠ[𝓝 0] (placed J ∘ C) ∧
      ∀ z,AnalyticAt ℝ A z ∧ AnalyticAt ℝ B z ∧ ∀ u v,
        Tilt.derivativeMetric A z u v=principalCoverMetric S γ (fun _=>1) z u v ∧
        Tilt.derivativeMetric B z u v=principalCoverMetric S γ (fun i=>(d i)⁻¹) z u v := by
  have localD:=physical_cover_local_developments pos inj net law
  have an:=work_parameter_plane_analytic pos inj γ (physicalWorkLift L X F.base.coords)
  have positive:=physical_work_plane_positive pos inj net law initial
  obtain ⟨A,ea,aa,ma⟩:=global_cover_development an positive γ _ (fun _=>zero_lt_one) _
    (localD.mono fun _ h=>⟨h.1,fun u v=>(h.2.2 u v).1⟩)
  obtain ⟨B,eb,ab,mb⟩:=global_cover_development an positive γ _ (fun i=>inv_pos.mpr (pos i)) _
    (localD.mono fun _ h=>⟨h.2.1,fun u v=>(h.2.2 u v).2⟩)
  exact ⟨A,B,ea,eb,fun z=>⟨aa z,ab z,fun u v=>⟨ma z u v,mb z u v⟩⟩⟩

/-- Two globally analytic developments with the same marked germ agree
at every point, fixing the Euclidean gauge once the placement is specified. -/
theorem marked_development_unique (A B : V → V) (a : ∀ z,AnalyticAt ℝ A z)
    (b : ∀ z,AnalyticAt ℝ B z) (agree : A =ᶠ[𝓝 0] B) : A=B :=
  AnalyticOnNhd.eq_of_eventuallyEq (fun z _=>a z) (fun z _=>b z) agree

/-- At every finite cover point the derivative of a development of either
positive ruler is bijective. No metric-completeness hypothesis enters. -/
theorem cover_development_derivative_bijective {S : ℝ × ℝ → Vec 6 × V}
    (positive : ∀ p i,0<(S p).2 i) (γ : ℝ) {w : V} (weights : ∀ i,0<w i) (A : V → V) (z : V)
    (metric : ∀ u v,Tilt.derivativeMetric A z u v=principalCoverMetric S γ w z u v) :
    Function.Bijective (fderiv ℝ A z) := by
  have inj : Function.Injective (fderiv ℝ A z) := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro u hu
    by_contra ne
    have h:=principal_cover_metric_positive positive γ weights z u ne
    rw [← metric] at h
    change 0<dot (fderiv ℝ A z u) (fderiv ℝ A z u) at h
    change fderiv ℝ A z u=0 at hu
    simp [hu,dot] at h
  exact ⟨inj,LinearMap.surjective_of_injective (f:=(fderiv ℝ A z).toLinearMap) inj⟩
end
end Ericksen.OneTwist
