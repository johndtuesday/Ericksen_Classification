import Ericksen.RepeatedSphereRates
import Mathlib.Topology.Order.IntermediateValue

namespace Ericksen.Repeated
open Set Filter Topology Metric

/-- Agreement as germs of products of two affine functions normalized at zero
determines the sum and product of their slopes, also at a repeated or zero slope. -/
theorem normalized_ruling_coefficients {a b c d : ℝ}
    (h : ∀ᶠ v in 𝓝 (0 : ℝ), (1+a*v)*(1+b*v) = (1+c*v)*(1+d*v)) :
    a+b=c+d ∧ a*b=c*d := by
  obtain ⟨r,hr,ball⟩ := Metric.mem_nhds_iff.mp h
  let s := r/2
  have hs : 0 < s := by dsimp [s]; positivity
  have hp := ball (show s ∈ Metric.ball (0 : ℝ) r by
    simpa [Real.dist_eq,abs_of_pos hs,s,abs_of_pos hr] using (show r/2 < r by linarith))
  have hn := ball (show -s ∈ Metric.ball (0 : ℝ) r by
    simpa [Real.dist_eq,abs_of_pos hs,s,abs_of_pos hr] using (show r/2 < r by linarith))
  change (1+a*s)*(1+b*s)=(1+c*s)*(1+d*s) at hp
  change (1+a*(-s))*(1+b*(-s))=(1+c*(-s))*(1+d*(-s)) at hn
  have sum : (a+b-c-d)*s=0 := by linear_combination (hp-hn)/2
  have prod : (a*b-c*d)*(s*s)=0 := by linear_combination (hp+hn)/2
  constructor
  · linarith [(mul_eq_zero.mp sum).resolve_right hs.ne']
  · linarith [(mul_eq_zero.mp prod).resolve_right (mul_ne_zero hs.ne' hs.ne')]

/-- A continuous, labeled slope cannot switch between the two roots on a
connected family of rulings. Continuity of just one slope suffices. -/
theorem ruling_slopes_constant {I : Set ℝ} {u₀ : ℝ} {a b : ℝ → ℝ}
    (conn : IsPreconnected I) (mark : u₀ ∈ I) (continuous : ContinuousOn a I)
    (product : ∀ u ∈ I, ∀ᶠ v in 𝓝 (0 : ℝ),
      (1+a u*v)*(1+b u*v) = (1+a u₀*v)*(1+b u₀*v)) :
    ∀ u ∈ I, a u = a u₀ ∧ b u = b u₀ := by
  have coeff u (hu : u ∈ I) := normalized_ruling_coefficients (product u hu)
  have roots u (hu : u ∈ I) : a u = a u₀ ∨ a u = b u₀ := by
    obtain ⟨sum, prod⟩ := coeff u hu
    have eq : (a u-a u₀)*(a u-b u₀)=0 := by linear_combination a u*sum-prod
    simpa only [mul_eq_zero,sub_eq_zero] using eq
  intro u hu
  have same : a u=a u₀ := by
    by_contra ne
    have other := (roots u hu).resolve_left ne
    let mid := (a u₀ + a u)/2
    have hit : mid ∈ a '' I := by
      rcases lt_or_gt_of_ne ne with lt | gt
      · apply conn.intermediate_value hu mark continuous
        constructor <;> dsimp [mid] <;> linarith
      · apply conn.intermediate_value mark hu continuous
        constructor <;> dsimp [mid] <;> linarith
    obtain ⟨w,hw,eq⟩ := hit
    rcases roots w hw with left | right
    · exact ne (by dsimp [mid] at eq; linarith)
    · exact ne (by dsimp [mid] at eq; linarith)
  exact ⟨same,by linarith [(coeff u hu).1]⟩
end Ericksen.Repeated
