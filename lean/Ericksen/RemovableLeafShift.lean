import Ericksen.LeafShiftCharts

namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- Pull both the placement and the full measured metric into the actual
translated chart; the new cross term contains only Q. -/
theorem developed_time_leaf_metric {u v P Q : V → ℝ} {d : V} (F : Chart) {H : ℝ → ℝ}
    (sm : ContDiff ℝ ∞ H) (fixpt : H (F.base.coords 0)=0)
    (slope : ∀ᶠ y in 𝓝 F.base.coords,deriv H (y 0)=P y)
    (metric : ∀ᶠ y in 𝓝 F.base.coords,∀ A B,Tilt.derivativeMetric (placed F) y A B=fullLeafMetric u v P Q d y A B) :
    let φ:=timeLeafMap H
    ∀ᶠ y in 𝓝 F.base.coords,∀ A B,Tilt.derivativeMetric (placed (timeLeafChart F H sm fixpt)) y A B=
      adaptedLeafMetric (u ∘ φ) (v ∘ φ) (Q ∘ φ) d y A B := by
  intro φ
  have pt : φ F.base.coords=F.base.coords := by simp [φ,timeLeafMap,fixpt]
  have lim : Tendsto φ (𝓝 F.base.coords) (𝓝 F.base.coords) := by
    have t : Tendsto φ (𝓝 F.base.coords) (𝓝 (φ F.base.coords)) := (time_leaf_calculus sm).1.continuous.continuousAt.tendsto
    rwa [pt] at t
  filter_upwards [lim.eventually slope,lim.eventually metric,lim.eventually (F.openSource.mem_nhds F.hasBase)] with y rate m mem
  intro A B
  have df : DifferentiableAt ℝ (placed F) (φ y) := (F.smooth.contDiffAt (F.openSource.mem_nhds mem)).differentiableAt (by decide)
  change Tilt.derivativeMetric (placed F ∘ φ) y A B=_
  unfold Tilt.derivativeMetric
  rw [(df.hasFDerivAt.comp y ((time_leaf_calculus sm).2.1 y)).fderiv];simp only [ContinuousLinearMap.comp_apply]
  apply (m _ _).trans
  apply time_leaf_metric
  simpa [φ,timeLeafMap,basisVector] using rate

/-- Appendix E's single-shear exclusion in the unreduced D.1 chart.
P_x=P_y=Q_y=0 locally, so a true time-dependent coordinate translation
removes P and returns Q_x=0 at the original mark. No transport, curvature,
prescribed primitive, or a priori symmetry is required. -/
theorem single_shear_full_chart {u v P Q : V → ℝ} {d₁ d₂ d₃ : ℝ} (F J : Chart)
    (base : J.base.coords=F.base.coords)
    (su : ContDiffAt ℝ ∞ u F.base.coords) (sv : ContDiffAt ℝ ∞ v F.base.coords)
    (sq : ContDiffAt ℝ ∞ Q F.base.coords) (sp : ∀ᶠ y in 𝓝 F.base.coords,ContDiffAt ℝ ∞ P y)
    (p₁ : 0<d₁) (p₂ : 0<d₂) (p₃ : 0<d₃) (n₂₁ : d₂≠d₁) (n₂₃ : d₂≠d₃) (n₃₁ : d₃≠d₁)
    (unit : d₃*d₁*d₂=1)
    (shifts : ∀ᶠ y in 𝓝 F.base.coords,pd 1 P y=0 ∧ pd 2 Q y=0 ∧ pd 2 P y=0)
    (meters : ∀ᶠ y in 𝓝 F.base.coords,∀ A B,
      Tilt.derivativeMetric (placed F) y A B=fullLeafMetric u v P Q (fun _=>1) y A B ∧
      Tilt.derivativeMetric (placed J) y A B=fullLeafMetric u v P Q ![d₃,d₁,d₂] y A B) : pd 1 Q F.base.coords=0 := by
  let z:=F.base.coords
  obtain ⟨H,sm,fixpt,slope⟩:=leaf_time_primitive sp (shifts.mono fun _ h=>⟨h.1,h.2.2⟩)
  let φ:=timeLeafMap H
  have pt : φ z=z := by simp [φ,z,timeLeafMap,fixpt]
  have lim : Tendsto φ (𝓝 z) (𝓝 z) := by
    have t : Tendsto φ (𝓝 z) (𝓝 (φ z)) := (time_leaf_calculus sm).1.continuous.continuousAt.tendsto
    rwa [pt] at t
  have reg {f : V → ℝ} (h : ContDiffAt ℝ ∞ f z) : ContDiffAt ℝ ∞ (f ∘ φ) z :=
    (show ContDiffAt ℝ ∞ f (φ z) by rwa [pt]).comp z (time_leaf_calculus sm).1.contDiffAt
  have sj : H (J.base.coords 0)=0 := by rwa [base]
  have mf:=developed_time_leaf_metric F sm fixpt slope (meters.mono fun _ h A B=>(h A B).1)
  have mj:=developed_time_leaf_metric J sm sj (base ▸ slope) (base ▸ meters.mono fun _ h A B=>(h A B).2)
  rw [base] at mj
  have localQ := (sq.of_le (by decide : (1:WithTop ℕ∞)≤∞)).eventually (by norm_num)
  have qy : pd 2 (Q ∘ φ) =ᶠ[𝓝 z] fun _=>0 := by
    filter_upwards [lim.eventually (localQ.and shifts)] with y e
    exact (time_leaf_transverse sm (e.1.differentiableAt le_rfl) (by decide)).trans e.2.2.1
  have out := one_shear_from_metrics (timeLeafChart F H sm fixpt) (timeLeafChart J H sm sj) base
    (reg su) (reg sv) (reg sq) p₁ p₂ p₃ n₂₁ n₂₃ n₃₁ unit qy
    ((mf.and mj).mono fun _ ⟨a,b⟩ A B=>⟨a A B,b A B⟩)
  change pd 1 (Q ∘ φ) z=0 at out
  have old := time_leaf_transverse sm (f:=Q) (y:=z) (i:=1)
    (show DifferentiableAt ℝ Q (φ z) by rw [pt];exact sq.differentiableAt (by decide)) (by decide)
  change pd 1 (Q ∘ φ) z=pd 1 Q (φ z) at old
  rwa [old,pt] at out
end
end Ericksen.OneTwist
