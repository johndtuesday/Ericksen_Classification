import Ericksen.WeakMeridianTests
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

namespace Ericksen.Variable
open Set Filter Topology MeasureTheory Matrix Ericksen.Local Ericksen.Phase Ericksen.Plane Ericksen.Plane.RadialLift
open scoped ContDiff ENNReal NNReal
noncomputable section

/-- Converting the four-dimensional polar radial measure to the ordinary
positive real line introduces exactly the cubic Jacobian. -/
theorem cubic_ray_integral (f : ℝ→ℝ) :
    (∫ r : Ioi (0:ℝ), f r ∂Measure.volumeIoiPow 3) = ∫ r in Ioi (0:ℝ),r^3*f r := by
  simp only [Measure.volumeIoiPow,ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul,integral_subtype_comap measurableSet_Ioi
    (fun r : ℝ=>Real.toNNReal (r^3) • f r)]
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    simp [NNReal.smul_def,Real.toNNReal_of_nonneg (pow_nonneg hr.le 3)]
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

/-- Vanishing integrals on all Euclidean unit rays, with the cubic radial
Jacobian, force the Cartesian integral in four transverse dimensions to vanish. -/
theorem integral_zero_of_cubic_rays {f : X→ℝ} (hf : Integrable f)
    (rays : ∀ n : X,radius n=1 → ∫ r in Ioi (0:ℝ),r^3*f (r • n)=0) : ∫ x,f x=0 := by
  let E := EuclideanSpace ℝ (Fin 4)
  let e := EuclideanSpace.measurableEquiv (Fin 4)
  let μ : Measure E := volume
  let b := homeomorphUnitSphereProd E
  let g := fun p : Metric.sphere (0:E) 1 × Ioi (0:ℝ) => f (e (b.symm p).1)
  have mp := EuclideanSpace.volume_preserving_measurableEquiv (Fin 4)
  have hp := μ.measurePreserving_homeomorphUnitSphereProd
  have dim : Module.finrank ℝ E - 1=3 := by simp [E]
  have ie : Integrable (f ∘ e) μ := (mp.integrable_comp_emb e.measurableEmbedding).mpr hf
  have ig : Integrable g (μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E-1))) := by
    apply (hp.integrable_comp_emb b.measurableEmbedding).mp
    change Integrable (fun x=>f (e (b.symm (b x)).1)) _
    simpa only [Homeomorph.symm_apply_apply,Function.comp_def] using (integrableOn_iff_comap_subtypeVal
      (measurableSet_singleton (0:E)).compl).mp ie.integrableOn
  calc
    (∫ x,f x) = ∫ x : E,f (e x) ∂μ := (mp.integral_comp e.measurableEmbedding f).symm
    _ = ∫ x : ({0}ᶜ:Set E),f (e x.1) ∂(μ.comap (↑)) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl (fun x=>f (e x)),restrict_compl_singleton]
    _ = ∫ p,g p ∂μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E-1)) := by
      have h := hp.integral_comp b.measurableEmbedding g
      change (∫ x,f (e (b.symm (b x)).1) ∂μ.comap (↑))=_ at h
      simpa only [Homeomorph.symm_apply_apply] using h
    _ = 0 := by
      rw [integral_prod _ ig,dim]
      apply integral_eq_zero_of_ae
      filter_upwards with θ
      change (∫ r : Ioi (0:ℝ), f ((r:ℝ) • e θ.1) ∂Measure.volumeIoiPow 3)=0
      rw [cubic_ray_integral (fun r=>f (r • e θ.1))]
      apply rays
      have hn := mem_sphere_zero_iff_norm.mp θ.2
      change Real.sqrt (∑ i,(θ.1 i)^2)=1
      rw [EuclideanSpace.norm_eq] at hn
      simpa only [Real.norm_eq_abs,sq_abs] using hn

/-- Fubini in the axial variable followed by four-dimensional polar
disintegration. Each angular test is allowed to depend on height. -/
theorem meridian_integral_zero {g : Space→ℝ} (hg : Integrable g)
    (rays : ∀ n : X,radius n=1 → ∫ r in Ioi (0:ℝ),r^3*(∫ z : ℝ,g (r • n,z))=0) :
    ∫ p,g p=0 := by
  rw [show (volume : Measure Space)=volume.prod volume from rfl,integral_prod _ hg]
  exact integral_zero_of_cubic_rays hg.integral_prod_left rays

end
end Ericksen.Variable

