import Ericksen.PhysicalTranslationTangent
import Ericksen.MetricPressure
namespace Ericksen.Frame
noncomputable section
open Set Filter Topology Local Phase Cartesian Matrix
open scoped ContDiff

def constantTranslation (u : V) : Generator 0 := ⟨u,0,by simp [dot]⟩
theorem constantTranslation_field (u x : V) : (constantTranslation u).field x=u := by simp [constantTranslation,Generator.field]

def axisForm (u : V) : V →L[ℝ] ℝ := ∑ i,u i • (ContinuousLinearMap.proj i : V →L[ℝ] ℝ)
theorem axisForm_apply (u w : V) : axisForm u w=dot u w := by simp [axisForm,dot,ContinuousLinearMap.sum_apply]

private theorem axis_ne {u : V} (nz : u≠0) : dot u u≠0 := by
  intro h; apply nz; funext i
  have each := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (u j)).mp h i (Finset.mem_univ _)
  exact (mul_self_eq_zero.mp each)

def translationShear (f : V → V) (u v : V) (x : V) : ℝ := axisForm v (f x)-(dot v v/dot u u)*axisForm u x
def shearLaplacian (ψ : V → ℝ) (x : V) := ∑ j,partialD j (partialD j ψ) x

private theorem shearDeriv (f : V → V) {x : V} (df : DifferentiableAt ℝ f x) (u v w : V) :
    fderiv ℝ (translationShear f u v) x w=dot v (fderiv ℝ f x w)-(dot v v/dot u u)*dot u w := by
  have h := ((axisForm v).hasFDerivAt.comp x df.hasFDerivAt).sub ((axisForm u).hasFDerivAt.const_mul (dot v v/dot u u))
  change fderiv ℝ (fun z => (axisForm v ∘ f) z- (dot v v/dot u u)*axisForm u z) x w=_
  rw [h.fderiv]; simp [axisForm_apply]

theorem shear_principal_iff (f : V → V) {x : V} (df : DifferentiableAt ℝ f x) {u v : V}
    (nu : u≠0) (push : fderiv ℝ f x u=v) :
    fderiv ℝ (translationShear f u v) x u=0 ∧
      (fderiv ℝ (translationShear f u v) x=0 ↔
        ∃ ell : ℝ, ∀ w : V, dot (fderiv ℝ f x u) (fderiv ℝ f x w)=ell*dot u w) := by
  have n := axis_ne nu
  refine ⟨by rw [shearDeriv f df,push,div_mul_cancel₀ _ n,sub_self],?_⟩
  constructor
  · intro null; refine ⟨dot v v/dot u u,?_⟩; intro w
    have h := DFunLike.congr_fun null w
    rw [shearDeriv f df] at h; rw [push]; exact sub_eq_zero.mp h
  · rintro ⟨l,h⟩
    have e : dot v v=l*dot u u := by simpa only [push] using h u
    have k := (div_eq_iff n).mpr e
    apply ContinuousLinearMap.ext; intro w; rw [shearDeriv f df,k,← push,h]; simp

theorem matched_translation_segment (f : V → V) {x u v : V} {a : ℝ}
    (h : ∀ r∈uIcc 0 a, DifferentiableAt ℝ f (x+r • u) ∧ fderiv ℝ f (x+r • u) u=v) :
    f (x+a • u)=f x+a • v := by
  have der (r) (hr : r∈uIcc 0 a) : HasDerivAt (fun r : ℝ => f (x+r • u)) v r := by
    have d : HasDerivAt (fun r : ℝ => x+r • u) u r := by simpa using (((hasDerivAt_id r).smul_const u).const_add x)
    exact (h r hr).2 ▸ (h r hr).1.hasFDerivAt.comp_hasDerivAt r d
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt der (intervalIntegrable_const)
  simp only [intervalIntegral.integral_const,sub_zero,zero_smul,add_zero] at eq
  rw [eq]; abel

theorem shear_gradient_flux (f : V → V) {x : V} (df : DifferentiableAt ℝ f x) (u v : V)
    (push : fderiv ℝ f x u=v) (i : Fin 3) :
    partialD i (translationShear f u v) x=killingFlux (pullMetric f) (constantTranslation u) x i-
      (dot v v/dot u u)*(axisForm u (basisVector i)) := by
  rw [partialD,shearDeriv f df,axisForm_apply]
  congr 1
  simp only [killingFlux,constantTranslation_field,pullMetric,chartJac_eq df,← Matrix.mulVec_mulVec,mat_action,push]
  unfold dot; change (∑ j,v j*(jac f x j i))=_
  simp [Matrix.mulVec,dotProduct,mul_comm]

theorem shear_laplacian_force (f : V → V) {x : V} (u v : V) (reg : ContDiffAt ℝ 2 f x)
    (law : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y ∧ fderiv ℝ f y u=v) :
    shearLaplacian (translationShear f u v) x=forceSlope f (constantTranslation u) x := by
  have sym : ∀ᶠ z in 𝓝 x, ∀ i j,pullMetric f z i j=pullMetric f z j i := by
    apply Filter.Eventually.of_forall; intro z i j
    have e : (pullMetric f z).transpose=pullMetric f z := by simp [pullMetric,transpose_mul]
    exact congrFun (congrFun e j) i
  rw [forceSlope,← killing_flux_div _ _ (pullMetric_diff f reg) sym]
  apply Finset.sum_congr rfl; intro i _
  have e : partialD i (translationShear f u v) =ᶠ[𝓝 x] (fun z => killingFlux (pullMetric f) (constantTranslation u) z i-
      (dot v v/dot u u)*axisForm u (basisVector i)) := law.mono fun z h => shear_gradient_flux f h.1 u v h.2 i
  simp only [partialD,e.fderiv_eq,fderiv_sub_const]

theorem TranslationChartAt.shear_poisson {d T U u v y} (a : TranslationChartAt d T U u v y) :
    ∃ P Q : ℝ, (∀ᶠ x in 𝓝 a.frame.chart.base.coords, shearLaplacian (translationShear (placed a.frame.chart) u v) x=P) ∧
    ∀ᶠ z in 𝓝 y, shearLaplacian (translationShear (inverseCoord a.frame.chart) v u) z=Q := by
  let c := a.frame.chart
  obtain ⟨p,q,bp,bq⟩ := metric_pressures_of_incompressible c a.frame.inc
  have each (f : V → V) (u v x : V) (sm : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 2 f z)
      (push : ∀ᶠ z in 𝓝 x,fderiv ℝ f z u=v) (p : V → ℝ)
      (b : pressureBalances (pullMetric f) p x) :
      ∃ P : ℝ,∀ᶠ z in 𝓝 x,shearLaplacian (translationShear f u v) z=P := by
    have law := (sm.mono fun _ h => h.differentiableAt (by norm_num)).and push
    have slope := forceSlope_germ (constantTranslation u) (constantTranslation v) f sm.self_of_nhds
      (by simpa only [constantTranslation_field] using law) b
    refine ⟨forceSlope f (constantTranslation u) x,?_⟩
    filter_upwards [sm,eventually_eventually_nhds.mpr law,slope] with z h l s
    exact (shear_laplacian_force f u v h l).trans s
  have reg : ∀ᶠ z in 𝓝 c.base.coords, ContDiffAt ℝ 2 (placed c) z := by
    filter_upwards [c.openSource.mem_nhds c.hasBase] with z hz
    exact (a.analytic_forward z hz).contDiffAt
  obtain ⟨P,hp⟩ := each (placed c) u v c.base.coords reg
    (Filter.mem_of_superset (c.openSource.mem_nhds c.hasBase) a.forward_translation) p bp
  have hy : y∈c.target := a.marked ▸ c.mapsTo _ c.hasBase
  have invReg : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ 2 (inverseCoord c) z := by
    filter_upwards [c.openTarget.mem_nhds hy] with z hz
    exact (c.smoothInverse.contDiffAt (c.openTarget.mem_nhds hz)).of_le (show (2 : WithTop ℕ∞) ≤ ∞ by decide)
  obtain ⟨Q,hq⟩ := each (inverseCoord c) v u y invReg
    (Filter.mem_of_superset (c.openTarget.mem_nhds hy) a.inverse_translation) q (a.marked ▸ bq)
  exact ⟨P,Q,hp,hq⟩
end
end Ericksen.Frame
