import Ericksen.FrameScale
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod

namespace Ericksen.Plane
noncomputable section
open Matrix Local Frame

/-- Chain rule for a weighted state slot when the logarithmic radius
derivative is θ. The formula also covers weight zero. -/
theorem weighted_slot_derivative (w : ℕ) (ρ s : ℝ → ℝ) (t θ ds : ℝ)
    (dr : HasDerivAt ρ (θ * ρ t) t) (hs : HasDerivAt s ds t) :
    HasDerivAt (fun a => (ρ a)^w * s a) ((ρ t)^w * ds + θ * w * ((ρ t)^w * s t)) t := by
  convert (dr.pow w).mul hs using 1
  cases w with
  | zero => simp
  | succ n => simp [pow_succ]; ring

/-- The three generator components carry inverse length weight. -/
theorem reciprocal_slot_derivative (ρ u : ℝ → ℝ) (t θ du : ℝ) (nz : ρ t ≠ 0)
    (dr : HasDerivAt ρ (θ * ρ t) t) (hu : HasDerivAt u du t) :
    HasDerivAt (fun a => u a / ρ a) (du / ρ t - θ * (u t / ρ t)) t := by
  convert hu.div dr nz using 1
  field_simp; ring

/-- The actual Cartesian derivative of the jointly normalized curve
has both Euler terms, with opposite signs on state and generator slots. -/
theorem normalized_curve_derivative (S : ℝ → Vec 17) (u : ℝ → V) (ρ : ℝ → ℝ) (t θ : ℝ)
    (ds : Vec 17) (du : V) (nz : ρ t ≠ 0) (dr : HasDerivAt ρ (θ * ρ t) t)
    (hs : HasDerivAt S ds t) (hu : HasDerivAt u du t) :
    HasDerivAt (fun a => Sum.elim (dilation (ρ a) (S a)) (fun k => u a k / ρ a))
      (Sum.elim (fun j => (ρ t)^weight j * ds j + θ * weight j * dilation (ρ t) (S t) j)
        (fun k => du k / ρ t - θ * (u t k / ρ t))) t := by
  apply hasDerivAt_pi.mpr
  intro i
  cases i with
  | inl j => exact weighted_slot_derivative (weight j) ρ (fun a => S a j) t θ (ds j) dr (hasDerivAt_pi.mp hs j)
  | inr k => exact reciprocal_slot_derivative ρ (fun a => u a k) t θ (du k) nz dr (hasDerivAt_pi.mp hu k)

end
end Ericksen.Plane
