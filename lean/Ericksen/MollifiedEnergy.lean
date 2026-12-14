import Ericksen.WeakMollification

namespace Ericksen.Plane.RadialLift
open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ContDiff Convolution
noncomputable section

/-- Pointwise energy of a mollified weak field is bounded by its mollified
Euclidean energy density. The comparison uses the same density constant one
for every nonnegative smooth compact kernel of unit mass. -/
theorem mollified_gradient_energy {V : Space → ℝ} {D : Space → Space}
    (loc : LocallyIntegrable V) (eloc : LocallyIntegrable (fun p => pairing (D p) (D p)))
    (weak : ∀ φ : Space → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ w : Space,
      Integrable (fun p => φ p*pairing w (D p)) ∧
      (∫ p, V p*pairing w (cartesianGradient φ p)) = -(∫ p, φ p*pairing w (D p)))
    {k : Space → ℝ} (reg : ContDiff ℝ ∞ k) (hc : HasCompactSupport k)
    (nn : ∀ p, 0 ≤ k p) (mass : (∫ p, k p) = 1) (x : Space) :
    let F := V ⋆[lsmul ℝ ℝ, volume] k
    let G := cartesianGradient F x
    pairing G G ≤ ((fun p => pairing (D p) (D p)) ⋆[lsmul ℝ ℝ, volume] k) x := by
  intro F G
  letI : (volume : Measure Space).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
  let e := fun p => pairing (D p) (D p)
  let q := pairing G G
  let t := fun y : Space => k (x-y)
  have rt : ContDiff ℝ ∞ t := reg.comp (contDiff_const.sub contDiff_id)
  have ct : HasCompactSupport t := hc.comp_homeomorph (Homeomorph.subLeft x)
  have ti := rt.continuous.integrable_of_hasCompactSupport ct (μ := volume)
  have tm : (∫ y, t y) = 1 := by simpa [t,integral_sub_left_eq_self] using mass
  have ei : Integrable (fun y => e y*t y) := hc.convolutionExists_right (lsmul ℝ ℝ) eloc reg.continuous x
  have di := (weak t rt ct G).1
  have eq : q = ∫ y, t y*pairing G (D y) :=
    weak_mollified_derivative loc (fun φ hφ hc w => (weak φ hφ hc w).2) reg hc x G
  have a : Integrable (fun y => 2*(t y*pairing G (D y))) := di.const_mul 2
  have b : Integrable (fun y => q*t y) := ti.const_mul q
  have pt (y : Space) : 2*(t y*pairing G (D y)) ≤ q*t y+e y*t y := by
    have sq := pairing_nonneg (G-D y)
    have pd : 2*pairing G (D y) ≤ q+e y := by
      simp [q,e,pairing,Fin.sum_univ_four] at sq ⊢
      linarith only [sq]
    linarith only [mul_le_mul_of_nonneg_right pd (nn (x-y))]
  have est := integral_mono a (show Integrable (fun y => q*t y+e y*t y) from b.add ei) pt
  rw [integral_add b ei,integral_const_mul,integral_const_mul,←eq,tm,mul_one] at est
  change q ≤ ∫ y, e y*t y
  linarith only [est]

end
end Ericksen.Plane.RadialLift
