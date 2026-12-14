import Ericksen.QuotientDivergence

namespace Ericksen.Plane.RadialLift
open Set Filter Topology MeasureTheory Local Phase
open scoped ContDiff
noncomputable section

/-- A pair of globally defined phases for the same normalized mobility and
the same weighted source differ by a constant. Their full Cartesian
differentials agree at every positive-radius point (§H.6.5). -/
theorem global_phase_unique_at_common_source {A : P → Fin 2 → Fin 2 → ℝ} {ψ φ : P → ℝ}
    {H C D lo : ℝ} (hH : 0 ≤ H) (hC : 0 ≤ C) (hD : 0 ≤ D) (hlo : 0 < lo)
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun y => A y i j) {y | 0 < y 0})
    (sa : ∀ y : P, 0 < y 0 → ∀ i j, A y i j = A y j i ∧ |A y i j| ≤ H)
    (ell : ∀ y : P, 0 < y 0 → ∀ v : P, lo*(∑ i, v i^2) ≤ ∑ i, ∑ j, v i*A y i j*v j)
    (hψ : ContDiffOn ℝ 2 ψ {y | 0 < y 0}) (hφ : ContDiffOn ℝ 2 φ {y | 0 < y 0})
    (gψ : halfPlaneGradientBound ψ C) (gφ : halfPlaneGradientBound φ D)
    (same : ∀ y : P, 0 < y 0 → weightedFluxDivergence A ψ y = weightedFluxDivergence A φ y) :
    (∃ b : ℝ, EqOn (ψ-φ) (fun _ => b) {y | 0 < y 0}) ∧
      ∀ y : P, 0 < y 0 → fderiv ℝ ψ y = fderiv ℝ φ y := by
  have nh {y : P} (hy : 0 < y 0) : {q : P | 0 < q 0} ∈ 𝓝 y :=
    (isOpen_lt continuous_const (continuous_apply (0 : Fin 2))).mem_nhds hy
  have ds {y : P} (hy : 0 < y 0) : fderiv ℝ (ψ-φ) y = fderiv ℝ ψ y-fderiv ℝ φ y :=
    (((hψ.contDiffAt (nh hy)).differentiableAt (by norm_num)).hasFDerivAt.sub
     ((hφ.contDiffAt (nh hy)).differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have gb : halfPlaneGradientBound (ψ-φ) (2*(C+D)) := by
    intro y hy
    have a := gψ y hy
    have b := gφ y hy
    rw [ds hy]
    simp only [Fin.sum_univ_two,ContinuousLinearMap.sub_apply] at *
    let X := fderiv ℝ ψ y
    let Y := fderiv ℝ φ y
    have square (x z : ℝ) : (x-z)^2 ≤ 2*(x^2+z^2) := by nlinarith only [sq_nonneg (x+z)]
    have combined : (X (basisVector 0)-Y (basisVector 0))^2+(X (basisVector 1)-Y (basisVector 1))^2 ≤
        2*((C/y 0)^2+(D/y 0)^2) := by
      linarith only [square (X (basisVector 0)) (Y (basisVector 0)),square (X (basisVector 1)) (Y (basisVector 1)),a,b]
    apply combined.trans
    rw [mul_div_assoc,add_div]
    nlinarith only [sq_nonneg (C/y 0),sq_nonneg (D/y 0),mul_nonneg (div_nonneg hC hy.le) (div_nonneg hD hy.le)]
  have data : RegularWeightedEquation A (ψ-φ) H (2*(C+D)) :=
    ⟨hH,by positivity,ha,hψ.sub hφ,fun y hy i j => (sa y hy i j).2,gb,
      fun y hy => (weighted_divergence_phase_sub ha hψ hφ hy).trans (sub_eq_zero.mpr (same y hy))⟩
  obtain ⟨b,eq⟩ := weighted_half_plane_liouville data hlo (fun y hy i j => (sa y hy i j).1) ell
  refine ⟨⟨b,eq⟩,fun y hy => ?_⟩
  have near : ψ-φ =ᶠ[𝓝 y] fun _ => b := by
    filter_upwards [nh hy] with z hz
    exact eq hz
  exact sub_eq_zero.mp (by rw [←ds hy,near.fderiv_eq,fderiv_const]; rfl)

end
end Ericksen.Plane.RadialLift
