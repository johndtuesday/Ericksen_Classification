import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Ericksen.Plane.RadialLift

/-- Raising the dimension-five level inequality to the third power gives
integer powers throughout. The factor 128² is exactly 2¹⁴. -/
theorem scaled_level_decay {z : ℕ → ℝ} (nonneg : ∀ j, 0 ≤ z j) (initial : z 0 ≤ 1)
    (step : ∀ j, (128:ℝ)^3 * (z (j+1))^3 ≤ ((128:ℝ)^2)^j * (z j)^5) :
    ∀ j, (128:ℝ)^j * z j ≤ 1 := by
  intro j
  induction j with
  | zero => simpa using initial
  | succ j ih =>
    have commute : ((128:ℝ)^2)^j = ((128:ℝ)^j)^2 := by
      simp only [← pow_mul, Nat.mul_comm 2 j]
    have positive : 0 ≤ (128:ℝ)^j * z j :=
      mul_nonneg (by positivity) (nonneg j)
    have hlarge : ((128:ℝ)^j * z j)^5 ≤ 1 := by
      simpa using pow_le_pow_left₀ positive ih 5
    have hsmall : ((128:ℝ)^(j+1) * z (j+1))^3 ≤ 1 := by
      calc
        _ = ((128:ℝ)^j)^3 * ((128:ℝ)^3 * (z (j+1))^3) := by
          rw [pow_succ (128:ℝ) j]
          ring
        _ ≤ ((128:ℝ)^j)^3 * (((128:ℝ)^2)^j * (z j)^5) :=
          mul_le_mul_of_nonneg_left (step j) (by positivity)
        _ = ((128:ℝ)^j * z j)^5 := by rw [commute]; ring
        _ ≤ 1 := hlarge
    by_contra! larger
    have strict : (1:ℝ)^3 < ((128:ℝ)^(j+1) * z (j+1))^3 := by gcongr
    exact (not_lt_of_ge hsmall) (by simpa using strict)

end Ericksen.Plane.RadialLift
