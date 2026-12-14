import Ericksen.LogOscillation
import Mathlib.Analysis.Convolution

namespace Ericksen.Plane.RadialLift
open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ContDiff Convolution
noncomputable section

/-- A smooth compactly supported scalar kernel transfers the weak derivative
onto the field. This identity holds at every evaluation point and in every
Cartesian direction. The kernel may have either sign and arbitrary mass. -/
theorem weak_mollified_derivative {V : Space → ℝ} {D : Space → Space}
    (loc : LocallyIntegrable V)
    (weak : ∀ φ : Space → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ w : Space,
      (∫ p, V p*pairing w (cartesianGradient φ p)) = -(∫ p, φ p*pairing w (D p)))
    {k : Space → ℝ} (reg : ContDiff ℝ ∞ k) (hc : HasCompactSupport k) (x w : Space) :
    let F := V ⋆[lsmul ℝ ℝ, volume] k
    pairing w (cartesianGradient F x) = ∫ y, k (x-y)*pairing w (D y) := by
  intro F
  letI : (volume : Measure Space).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := lsmul ℝ ℝ
  have dk : ContDiff ℝ 1 k := reg.of_le (by simp)
  have d := hc.hasFDerivAt_convolution_right L loc dk x
  have intd := (hc.fderiv ℝ).convolutionExists_right (L.precompR Space) loc (dk.continuous_fderiv le_rfl) x
  have regTest : ContDiff ℝ ∞ (fun y => k (x-y)) := reg.comp (contDiff_const.sub contDiff_id)
  have hcTest : HasCompactSupport (fun y => k (x-y)) := hc.comp_homeomorph (Homeomorph.subLeft x)
  have eq (y : Space) : pairing w (cartesianGradient (fun z => k (x-z)) y) = -fderiv ℝ k (x-y) w := by
    have chain := ((dk.differentiable le_rfl (x-y)).hasFDerivAt.comp y
      ((hasFDerivAt_const x y).sub (hasFDerivAt_id y)))
    rw [pairing_gradient_eq_fderiv (regTest.differentiable (by simp) y)]
    change fderiv ℝ (k ∘ fun z => x-z) y w = _
    rw [chain.fderiv]
    simp
  have ibp := weak _ regTest hcTest w
  simp_rw [eq,mul_neg,integral_neg] at ibp
  rw [pairing_gradient_eq_fderiv d.differentiableAt]
  change fderiv ℝ (V ⋆[L, volume] k) x w = _
  rw [d.fderiv]
  unfold convolution
  rw [ContinuousLinearMap.integral_apply intd]
  exact neg_inj.mp ibp

end
end Ericksen.Plane.RadialLift
