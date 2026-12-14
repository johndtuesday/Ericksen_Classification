import AppendixJ.SpatialZero

namespace Ericksen.AppendixJ
variable (x : Fin 17 → ℂ) (F : Matrix (Fin 17) (Fin 3) ℂ)
variable (w : Fin 3 → ℂ) {t : ℂ}

/-- The Koszul coefficients are unchanged by a common, nonzero metric
rescaling. The cancellation concerns only the scale. -/
theorem constantGamma_rescale (ht : t ≠ 0) (i j k : Fin 3) :
    constantGamma x (fun n => t * w n) i j k = constantGamma x w i j k := by
  unfold constantGamma
  dsimp only
  rw [show 2 * (t * w k) = t * (2 * w k) by ring, mul_inv_rev]
  simp only [mul_assoc,← mul_sub,← mul_add, inv_mul_cancel_left₀ ht]

theorem spatialCurvature_rescale (ht : t ≠ 0) (i j k l : Fin 3) :
    spatialCurvature x F (fun n => t * w n) i j k l = spatialCurvature x F w i j k l := by
  simp only [spatialCurvature,constantCurvature,constantGamma_rescale _ _ ht]

theorem spatialFlat_rescale (ht : t ≠ 0) :
    SpatialFlat x F (fun n => t * w n) ↔ SpatialFlat x F w := by
  simp only [SpatialFlat,spatialCurvature_rescale _ _ _ ht]

/-- Normalize the metric by its middle diagonal entry, keeping the state
and the spatial derivative matrix fixed. -/
theorem spatialFlat_normalize (ht : w 1 ≠ 0) :
    SpatialFlat x F ![w 0 / w 1,1,w 2 / w 1] ↔ SpatialFlat x F w := by
  have e : ![w 0 / w 1,1,w 2 / w 1] = fun j => (w 1)⁻¹ * w j := by
    funext j
    fin_cases j <;> simp [div_eq_mul_inv,ht,mul_comm]
  rw [e,spatialFlat_rescale _ _ _ (inv_ne_zero ht)]

end Ericksen.AppendixJ
