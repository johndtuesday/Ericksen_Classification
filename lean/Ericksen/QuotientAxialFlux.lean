import Ericksen.AxialFlux

namespace Ericksen.Plane.RadialLift
open Set Filter Topology MeasureTheory Local Phase
open scoped ContDiff
noncomputable section

/-- The physical current for a normalized mobility A=M/r². -/
def physicalQuotientCurrent (A : P → Fin 2 → Fin 2 → ℝ) (ψ : P → ℝ) (y : P) : P :=
  fun i => (y 0)^2 * quotientFlux A ψ i y

/-- Entrywise C¹ mobility and a C² phase give a C¹ physical current on r>0. -/
theorem physical_current_regular {A : P → Fin 2 → Fin 2 → ℝ} {ψ : P → ℝ}
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun y => A y i j) {y | 0 < y 0})
    (reg : ContDiffOn ℝ 2 ψ {y | 0 < y 0}) (i : Fin 2) :
    ContDiffOn ℝ 1 (fun y => physicalQuotientCurrent A ψ y i) {y | 0 < y 0} := by
  intro y hy
  have nh : {z : P | 0 < z 0} ∈ 𝓝 y :=
    (isOpen_lt continuous_const (continuous_apply (0 : Fin 2))).mem_nhds hy
  apply ContDiffAt.contDiffWithinAt
  apply ((contDiff_apply ℝ ℝ (0 : Fin 2)).contDiffAt.pow 2).mul
  apply ContDiffAt.sum
  intro j _
  exact ((ha i j).contDiffAt nh).mul
    (((reg.contDiffAt nh).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const)

/-- With entry bound H and gradient bound C/r, each weighted physical
current component has absolute value at most 2 H C r². -/
theorem physical_current_bound {A : P → Fin 2 → Fin 2 → ℝ} {ψ : P → ℝ} {H C : ℝ}
    (hH : 0 ≤ H) (hC : 0 ≤ C)
    (bound : ∀ y : P, 0 < y 0 → ∀ i j, |A y i j| ≤ H)
    (grad : halfPlaneGradientBound ψ C) {y : P} (hy : 0 < y 0) (i : Fin 2) :
    |y 0 * physicalQuotientCurrent A ψ y i| ≤ (2*H*C)*(y 0)^2 := by
  let g := fun j : Fin 2 => fderiv ℝ ψ y (basisVector j)
  have gradComponent (j : Fin 2) : |g j| ≤ C/y 0 := by
    apply (sq_le_sq₀ (abs_nonneg _) (div_nonneg hC hy.le)).mp
    rw [sq_abs]
    exact (Finset.single_le_sum (f := fun j : Fin 2 => (g j)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ j)).trans (grad y hy)
  have term (j : Fin 2) : |A y i j*g j| ≤ H*(C/y 0) := by
    rw [abs_mul]
    exact mul_le_mul (bound y hy i j) (gradComponent j) (abs_nonneg _) hH
  have row : |quotientFlux A ψ i y| ≤ H*(C/y 0)+H*(C/y 0) := by
    rw [quotientFlux, Fin.sum_univ_two]
    exact (abs_add_le _ _).trans (add_le_add (term 0) (term 1))
  rw [physicalQuotientCurrent,abs_mul,abs_of_pos hy,abs_mul,abs_of_nonneg (sq_nonneg _)]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left row (sq_nonneg _)) hy.le).trans_eq
  field_simp
  ring

/-- The paper's r-weighted physical current has exactly the archived
weighted divergence, including for either signed pressure source. -/
theorem physical_current_divergence (A : P → Fin 2 → Fin 2 → ℝ) (ψ : P → ℝ) (y : P) :
    (∑ i : Fin 2, fderiv ℝ (fun z : P => z 0*physicalQuotientCurrent A ψ z i) y
      (basisVector i)) = weightedFluxDivergence A ψ y := by
  unfold weightedFluxDivergence physicalQuotientCurrent
  congr 1
  funext i
  rw [show (fun z : P => z 0 * (z 0 ^ 2 * quotientFlux A ψ i z)) =
    (fun z : P => z 0 ^ 3 * quotientFlux A ψ i z) by funext z; ring]

/-- For M=r²A the measured radial quantity Jʳ/r equals r (A∇ψ)ʳ.
Both the finite error and the long-axis limit follow from the sourced
quotient equation using only entry bounds, regularity and gradient growth. -/
theorem quotient_axial_flux {A : P → Fin 2 → Fin 2 → ℝ} {ψ : P → ℝ} {H C k : ℝ}
    (hH : 0 ≤ H) (hC : 0 ≤ C)
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun y => A y i j) {y | 0 < y 0})
    (reg : ContDiffOn ℝ 2 ψ {y | 0 < y 0})
    (bound : ∀ y : P, 0 < y 0 → ∀ i j, |A y i j| ≤ H)
    (grad : halfPlaneGradientBound ψ C)
    (source : ∀ y : P, 0 < y 0 → weightedFluxDivergence A ψ y = k*y 0)
    {r : ℝ} (hr : 0 < r) :
    let mean := fun L : ℝ => (∫ z in -L..L, r * quotientFlux A ψ 0 ![r,z])/(2*L)
    (∀ L : ℝ, 0 < L → |mean L-k/2| ≤ (2*H*C)*r/(3*L)) ∧
      Tendsto mean atTop (𝓝 (k/2)) := by
  have nonneg : 0 ≤ 2*H*C := by positivity
  have jb := fun y hy i => physical_current_bound hH hC bound grad (y := y) hy i
  have jd := fun y hy => (physical_current_divergence A ψ y).trans (source y hy)
  have normalize (z : ℝ) : physicalQuotientCurrent A ψ ![r,z] 0/r =
      r*quotientFlux A ψ 0 ![r,z] := by
    change r^2*_ /r = _
    field_simp
    ring
  constructor
  · intro L hL
    simpa only [normalize] using finite_axial_flux nonneg (physical_current_regular ha reg) jb jd hr hL
  · simpa only [normalize] using axial_flux_mean_tendsto nonneg (physical_current_regular ha reg) jb jd hr

/-- If the normalized radial current is independent of height on one
positive-radius line, its value there is forced by the source. -/
theorem axial_flux_height_independent {A : P → Fin 2 → Fin 2 → ℝ} {ψ : P → ℝ} {H C k : ℝ}
    (hH : 0 ≤ H) (hC : 0 ≤ C)
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun y => A y i j) {y | 0 < y 0})
    (reg : ContDiffOn ℝ 2 ψ {y | 0 < y 0})
    (bound : ∀ y : P, 0 < y 0 → ∀ i j, |A y i j| ≤ H)
    (grad : halfPlaneGradientBound ψ C)
    (source : ∀ y : P, 0 < y 0 → weightedFluxDivergence A ψ y = k*y 0)
    {r q : ℝ} (hr : 0 < r) (flat : ∀ z : ℝ, quotientFlux A ψ 0 ![r,z] = q) :
    r*q = k/2 := by
  have lim := (quotient_axial_flux hH hC ha reg bound grad source hr).2
  have ev : (fun L : ℝ => (∫ z in -L..L, r * quotientFlux A ψ 0 ![r,z])/(2*L)) =ᶠ[atTop]
      fun _ => r*q := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    simp only [flat,intervalIntegral.integral_const,smul_eq_mul]
    field_simp
    ring
  exact tendsto_nhds_unique tendsto_const_nhds (lim.congr' ev)

end
end Ericksen.Plane.RadialLift
