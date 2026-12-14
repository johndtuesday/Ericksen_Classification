import AppendixJ.VolumeDivision
import AppendixJ.ProjectionBasis

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000
namespace Ericksen.AppendixJ
open MvPolynomial
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K : Type} [Field K] [Algebra ℂ K] {Z : Ideal P} {m n : ℕ}

open Matrix
local notation "I" => Fin m
local notation "J" => Fin (m+1)
local notation "W" => (Fin m → K)

theorem push_scale {E Y : Type} [Field E] [Algebra ℂ E] [Algebra E K] [IsScalarTower ℂ E K]
    {S : ScaleAtlas K Y m} (C : ScaleCharts S) (b : E) (v : K) :
    logarithmicPush E C (algebraMap E K b * v) = b * logarithmicPush E C v := by
  change Algebra.trace E K (C.logVolume⁻¹ * (algebraMap E K b * v)) =
    b * Algebra.trace E K (C.logVolume⁻¹ * v)
  rw [mul_left_comm,← Algebra.smul_def,map_smul,smul_eq_mul]

variable {G : GenericSlice K Z} (π : FiniteBracketMap G m)
  {S : ScaleAtlas K (ProjectiveReading Z) m} (C : ScaleCharts S)

theorem FiniteBracketMap.torus_image (i : J) :
    algebraMap π.E K (torusCoordinate π.t i) = G.φ (π.f i) / G.φ (π.f 0) := by
  cases i using Fin.cases with
  | zero =>
    change algebraMap π.E K 1 = _
    rw [map_one,div_self (π.nz 0)]
  | succ i => exact π.ratio i

theorem FiniteBracketMap.ratio_image (p j : J) :
    algebraMap π.E K (chartRatio π.t p j) = G.normalizedMap π.f p (π.f j) := by
  rw [chartRatio,map_div₀,π.torus_image,π.torus_image,G.section_ratio π.system]
  exact div_div_div_cancel_right₀ (π.nz 0) _ _

theorem FiniteBracketMap.product_image (p q : J) :
    algebraMap π.E K (overlapProduct π.t p q) =
      G.normalizedMap π.f p (∏ j ∈ Finset.univ.erase q, π.f j) := by
  simp only [overlapProduct,map_prod,π.ratio_image]

theorem FiniteBracketMap.push_ratio (p j : J) (v : K) :
    logarithmicPush π.E C (G.normalizedMap π.f p (π.f j) * v) =
      chartRatio π.t p j * logarithmicPush π.E C v := by
  rw [← π.ratio_image,push_scale]

theorem FiniteBracketMap.push_overlap (p q : J) (N : ℕ) (v : K) :
    logarithmicPush π.E C ((G.normalizedMap π.f p (∏ j ∈ Finset.univ.erase q, π.f j)) ^ N * v) =
      (overlapProduct π.t p q) ^ N * logarithmicPush π.E C v := by
  rw [← π.product_image,← map_pow,push_scale]

end Ericksen.AppendixJ
