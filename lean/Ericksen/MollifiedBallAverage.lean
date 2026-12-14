import Ericksen.BallMollifiers

namespace Ericksen.Plane.RadialLift
open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ContDiff Convolution
noncomputable section

set_option maxHeartbeats 500000 in
/-- Convergence of the ball integrals for signed, locally integrable fields
under the same compactly supported approximate identity. -/
theorem localized_mollified_integral {k : ℕ → Space → ℝ}
    (kern : ∀ n, ContDiff ℝ ∞ (k n) ∧ HasCompactSupport (k n) ∧ (∀ p, 0 ≤ k n p) ∧
      (∫ p, k n p) = 1 ∧ Function.support (k n) ⊆ Metric.ball 0 1)
    (approx : ∀ f : Space → ℝ, LocallyIntegrable f → ∀ᵐ p : Space,
      Tendsto (fun n => (f ⋆[lsmul ℝ ℝ, volume] k n) p) atTop (𝓝 (f p)))
    {V : Space → ℝ} (loc : LocallyIntegrable V) (c : Space) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n => ∫ x in ellipticBall c r, (V ⋆[lsmul ℝ ℝ, volume] k n) x)
      atTop (𝓝 (∫ x in ellipticBall c r, V x)) := by
  letI : (volume : Measure Space).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := lsmul ℝ ℝ
  let B := ellipticBall c r
  let A := fun p => ‖V p‖
  let P := fun p => V p + A p
  have ia : LocallyIntegrable A := locallyIntegrable_iff.mpr (fun K hK => (loc.integrableOn_isCompact hK).norm)
  have ip : LocallyIntegrable P := loc.add ia
  have ha := localized_mollified_mass kern approx ia (fun _ => norm_nonneg _) c hr
  have hp := localized_mollified_mass kern approx ip (fun p => by change 0 ≤ V p+|V p|; linarith [neg_abs_le (V p)]) c hr
  have sum (n : ℕ) (x : Space) : (P ⋆[lsmul ℝ ℝ, volume] k n) x =
      (V ⋆[lsmul ℝ ℝ, volume] k n) x + (A ⋆[lsmul ℝ ℝ, volume] k n) x := by
    have exist {f : Space → ℝ} (hf : LocallyIntegrable f) :
        Integrable (fun y => f y*k n (x-y)) := by
      change ConvolutionExistsAt f (k n) x L volume
      exact (kern n).2.1.convolutionExists_right L hf (kern n).1.continuous x
    change (∫ y, (V y+A y)*k n (x-y)) = (∫ y, V y*k n (x-y)) + ∫ y, A y*k n (x-y)
    simp_rw [add_mul]; rw [integral_add (exist loc) (exist ia)]
  have intF (n : ℕ) {f : Space → ℝ} (hf : LocallyIntegrable f) :
      IntegrableOn (f ⋆[L, volume] k n) B := by
    have regular : ContDiff ℝ ∞ (f ⋆[L, volume] k n) :=
      (kern n).2.1.contDiff_convolution_right L hf (kern n).1
    exact integrableOn_ellipticBall (w := f ⋆[L, volume] k n) regular.continuous.locallyIntegrable c hr
  have mass : (∫ x in B, P x) - (∫ x in B, A x) = ∫ x in B, V x := by
    dsimp only [P]; rw [integral_add (integrableOn_ellipticBall loc c hr) (integrableOn_ellipticBall ia c hr),add_sub_cancel_right]
  have h := hp.sub ha
  rw [mass] at h
  apply h.congr
  intro n
  simp only [Pi.sub_apply,sum]
  apply sub_eq_iff_eq_add.mpr
  exact integral_add (intF n loc) (intF n ia)

end
end Ericksen.Plane.RadialLift
