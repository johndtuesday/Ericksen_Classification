import Ericksen.MaterialCoverSpeeds
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame Ericksen.Phase
open scoped ContDiff
noncomputable section

/-- Pulling back a measured diagonal material metric gives the cover
ruler as soon as the chart velocities and the three speeds agree. -/
theorem cover_development_metric {C D : V → V} {S : ℝ × ℝ → Vec 6 × V}
    (L : Fin 3 → V → ℝ) (X : V → V) (γ : ℝ) (w z : V)
    (dc : DifferentiableAt ℝ C z) (dd : DifferentiableAt ℝ D (C z))
    (metric : ∀ u v,Tilt.derivativeMetric D (C z) u v=netMetric L w (C z) u v)
    (directions : ∀ h i,fderiv ℝ C z h i=X (C z) i*principalCoverRead i h)
    (speeds : ∀ i,netSpeed L X i (C z)=principalCoverSpeed S γ i z) (u v : V) :
    Tilt.derivativeMetric (D ∘ C) z u v=principalCoverMetric S γ w z u v := by
  have pull : Tilt.derivativeMetric (D ∘ C) z u v=Tilt.derivativeMetric D (C z) (fderiv ℝ C z u) (fderiv ℝ C z v) := by
    simp only [Tilt.derivativeMetric,fderiv_comp z dd dc,ContinuousLinearMap.comp_apply]
  rw [pull,metric]
  apply Finset.sum_congr rfl
  intro i _
  rw [directions,directions,← speeds]
  simp only [netSpeed,netLapse,two_mul,Real.exp_add]
  ring

/-- Both actual Euclidean chart placements, composed with the material
clock map, induce the continued analytic rulers on one neighborhood of
zero. Both composed maps are smooth there. -/
theorem physical_cover_local_developments {d : V} {f : BasedFrame d} {F J : Chart}
    {L : Fin 3 → V → ℝ} {X : V → V} {γ : ℝ} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X γ y) :
    let o:=F.base.coords
    let C:=materialCoverMap o (X o) (fun i=>netAxisRate L X γ i o)
    let S:=workParameterPlane pos inj γ (physicalWorkLift L X o)
    ∀ᶠ z in 𝓝 0,ContDiffAt ℝ ∞ (placed F ∘ C) z ∧ ContDiffAt ℝ ∞ (placed J ∘ C) z ∧
      ∀ u v,Tilt.derivativeMetric (placed F ∘ C) z u v=principalCoverMetric S γ (fun _=>1) z u v ∧
        Tilt.derivativeMetric (placed J ∘ C) z u v=principalCoverMetric S γ (fun i=>(d i)⁻¹) z u v := by
  let o:=F.base.coords
  let A:=fun i=>netAxisRate L X γ i o
  let C:=materialCoverMap o (X o) A
  have rc:=material_cover_regular o (X o) A
  have cont : Tendsto C (𝓝 0) (𝓝 o) := rc.2 ▸ (rc.1 0).continuousAt.tendsto
  have jm : ∀ᶠ y in 𝓝 o,y∈J.source := by
    change J.source ∈ 𝓝 F.base.coords
    rw [← net.2.1];exact J.openSource.mem_nhds J.hasBase
  have fm : ∀ᶠ y in 𝓝 o,y∈F.source:=F.openSource.mem_nhds F.hasBase
  filter_upwards [cont.eventually (net.2.2.2.and (fm.and jm)),
    physical_material_cover_derivative inj net law,physical_material_cover_speeds pos inj net law] with z h dir speeds
  have a : ContDiffAt ℝ ∞ (placed F) (C z):=F.smooth.contDiffAt (F.openSource.mem_nhds h.2.1)
  have b : ContDiffAt ℝ ∞ (placed J) (C z):=J.smooth.contDiffAt (J.openSource.mem_nhds h.2.2)
  refine ⟨a.comp z (rc.1 z).contDiffAt,b.comp z (rc.1 z).contDiffAt,fun u v=>⟨?_,?_⟩⟩
  · exact cover_development_metric L X γ _ z (rc.1 z).differentiableAt (a.differentiableAt (by decide))
      (fun u v=>(h.1.2.2.2 u v).1) dir speeds u v
  · exact cover_development_metric L X γ _ z (rc.1 z).differentiableAt (b.differentiableAt (by decide))
      (fun u v=>(h.1.2.2.2 u v).2) dir speeds u v
end
end Ericksen.OneTwist
