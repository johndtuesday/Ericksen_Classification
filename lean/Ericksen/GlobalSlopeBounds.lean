import Ericksen.QuotientDivergence

namespace Ericksen.Plane.RadialLift
open Set Filter Topology MeasureTheory Local Phase
open scoped ContDiff
noncomputable section

/-- The two-dimensional quadratic form of a normalized quotient mobility. -/
def quotientForm (A : P → Fin 2 → Fin 2 → ℝ) (y v : P) := ∑ i, ∑ j, v i*A y i j*v j

private theorem linear_form (A B : P → Fin 2 → Fin 2 → ℝ) (s t : ℝ) (y v : P) :
    quotientForm (fun z i j => s*B z i j+t*A z i j) y v = s*quotientForm B y v+t*quotientForm A y v := by
  simp [quotientForm,Fin.sum_univ_two]; ring

/-- A coercive linear combination with zero weighted divergence forces the
phase to be constant on the whole positive half-plane. The two original
mobilities have independent entry bounds. -/
theorem phase_constant_of_mobility_combination {A B : P → Fin 2 → Fin 2 → ℝ}
    {ψ : P → ℝ} {H J C s t lo : ℝ} (hH : 0 ≤ H) (hJ : 0 ≤ J) (hC : 0 ≤ C) (hlo : 0 < lo)
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun y => A y i j) {y | 0 < y 0})
    (hb : ∀ i j, ContDiffOn ℝ 1 (fun y => B y i j) {y | 0 < y 0})
    (sa : ∀ y : P, 0 < y 0 → ∀ i j, A y i j = A y j i ∧ |A y i j| ≤ H)
    (sb : ∀ y : P, 0 < y 0 → ∀ i j, B y i j = B y j i ∧ |B y i j| ≤ J)
    (reg : ContDiffOn ℝ 2 ψ {y | 0 < y 0}) (grad : halfPlaneGradientBound ψ C)
    (coercive : ∀ y : P, 0 < y 0 → ∀ v : P, lo*(∑ i, v i^2) ≤ s*quotientForm B y v+t*quotientForm A y v)
    (cancel : ∀ y : P, 0 < y 0 → s*weightedFluxDivergence B ψ y+t*weightedFluxDivergence A ψ y = 0) :
    ∃ b : ℝ, EqOn ψ (fun _ => b) {y | 0 < y 0} := by
  let D := fun (y : P) (i j : Fin 2) => s*B y i j+t*A y i j
  have h : RegularWeightedEquation D ψ (|s| *J+|t| *H) C := by
    refine ⟨by positivity,hC,fun i j => (contDiffOn_const.mul (hb i j)).add (contDiffOn_const.mul (ha i j)),
      reg,?_,grad,?_⟩
    · intro y hy i j
      apply (abs_add_le (s*B y i j) (t*A y i j)).trans
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (sb y hy i j).2 (abs_nonneg s))
        (mul_le_mul_of_nonneg_left (sa y hy i j).2 (abs_nonneg t))
    · intro y hy
      exact (weighted_divergence_coeff_linear ha hb reg s t hy).trans (cancel y hy)
  apply weighted_half_plane_liouville h hlo
  · intro y hy i j
    dsimp [D]; rw [(sa y hy i j).1,(sb y hy i j).1]
  · intro y hy v
    exact (coercive y hy v).trans_eq (linear_form A B s t y v).symm

/-- Under the two sourced longitudinal equations and the spectral sandwich,
a nonconstant global phase forces two nonzero slopes of opposite signs.
Their signed ratio belongs to the closed stretch interval. -/
theorem nonconstant_phase_slope_interval {A B : P → Fin 2 → Fin 2 → ℝ} {ψ : P → ℝ}
    {H J C lo d₁ d₃ kPlus kMinus : ℝ} (hH : 0 ≤ H) (hJ : 0 ≤ J) (hC : 0 ≤ C)
    (hlo : 0 < lo) (hd : 0 < d₁)
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun y => A y i j) {y | 0 < y 0})
    (hb : ∀ i j, ContDiffOn ℝ 1 (fun y => B y i j) {y | 0 < y 0})
    (sa : ∀ y : P, 0 < y 0 → ∀ i j, A y i j = A y j i ∧ |A y i j| ≤ H)
    (sb : ∀ y : P, 0 < y 0 → ∀ i j, B y i j = B y j i ∧ |B y i j| ≤ J)
    (reg : ContDiffOn ℝ 2 ψ {y | 0 < y 0}) (grad : halfPlaneGradientBound ψ C)
    (ell : ∀ y : P, 0 < y 0 → ∀ v : P, lo*(∑ i, v i^2) ≤ quotientForm A y v)
    (spectral : ∀ y : P, 0 < y 0 → ∀ v : P, d₁*quotientForm A y v ≤ quotientForm B y v ∧
      quotientForm B y v ≤ d₃*quotientForm A y v)
    (forward : ∀ y : P, 0 < y 0 → weightedFluxDivergence A ψ y = kPlus*y 0)
    (inverse : ∀ y : P, 0 < y 0 → weightedFluxDivergence B ψ y = -kMinus*y 0)
    (nonconstant : ¬ ∃ b : ℝ, EqOn ψ (fun _ => b) {y | 0 < y 0}) :
    kPlus ≠ 0 ∧ kMinus ≠ 0 ∧ kPlus*kMinus < 0 ∧ -kMinus/kPlus ∈ Icc d₁ d₃ := by
  have exclude (s t L : ℝ) (pos : 0 < L)
      (form : ∀ y : P, 0 < y 0 → ∀ v : P, L*(∑ i, v i^2) ≤ s*quotientForm B y v+t*quotientForm A y v)
      (source : s*(-kMinus)+t*kPlus = 0) : False := by
    apply nonconstant (phase_constant_of_mobility_combination hH hJ hC pos ha hb sa sb reg grad form ?_)
    intro y hy
    rw [forward y hy,inverse y hy]
    linear_combination y 0 * source
  have kp : kPlus ≠ 0 := by
    intro zero
    exact exclude 0 1 lo hlo (by simpa using ell) (by simp [zero])
  let ratio := -kMinus/kPlus
  have id : ratio*kPlus = -kMinus := div_mul_cancel₀ _ kp
  have low : d₁ ≤ ratio := by
    by_contra! bad
    apply exclude 1 (-ratio) ((d₁-ratio)*lo) (mul_pos (sub_pos.mpr bad) hlo) _ (by linarith only [id])
    intro y hy v
    have a := mul_le_mul_of_nonneg_left (ell y hy v) (sub_nonneg.mpr bad.le)
    linarith only [a,(spectral y hy v).1]
  have high : ratio ≤ d₃ := by
    by_contra! bad
    apply exclude (-1) ratio ((ratio-d₃)*lo) (mul_pos (sub_pos.mpr bad) hlo) _ (by linarith only [id])
    intro y hy v
    have a := mul_le_mul_of_nonneg_left (ell y hy v) (sub_nonneg.mpr bad.le)
    linarith only [a,(spectral y hy v).2]
  have pos := hd.trans_le low
  have sign := mul_pos pos (sq_pos_of_ne_zero kp)
  have product : kPlus*kMinus < 0 := by linarith only [sign,congrArg (fun t : ℝ => t*kPlus) id]
  exact ⟨kp,fun z => by simp [z] at product,product,low,high⟩

end
end Ericksen.Plane.RadialLift
