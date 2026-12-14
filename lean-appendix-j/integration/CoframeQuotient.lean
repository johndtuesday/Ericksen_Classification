import CoframeGeometry
import SpatialRank
import AppendixJ.ScaleFamily

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
namespace Ericksen.AppendixJ.Integration
open Ericksen Local Frame Plane Compatibility MvPolynomial

variable {d : V} {I : Ideal StateRing}
local notation "Q" => StateRing ⧸ I

theorem normalized_ruler (s : Spectrum d) :
    SimpleRuler (↑(d 0 / d 1) : ℂ) 1 (↑(d 2 / d 1) : ℂ) := by
  constructor
  · exact_mod_cast div_ne_zero s.unit0 s.unit1
  · exact one_ne_zero
  · exact_mod_cast div_ne_zero s.unit2 s.unit1
  · exact_mod_cast (mt (div_eq_one_iff_eq s.unit1).mp (sub_ne_zero.mp s.gap01))
  · exact_mod_cast Ne.symm (mt (div_eq_one_iff_eq s.unit1).mp (sub_ne_zero.mp s.gap12).symm)
  · exact_mod_cast (fun e : d 2 / d 1 = d 0 / d 1 =>
      (sub_ne_zero.mp s.gap02) ((div_left_inj' s.unit1).mp e).symm)

variable (component : I ∈ (paperIdeal d).minimalPrimes)
include component

/-- The polynomial columns descend without a change of basis or any
choice of a smooth point. -/
theorem component_columns :
    spatialMatrix component = (circuitColumns d).map (Ideal.Quotient.mkₐ ℂ I) := by
  ext n i
  change Ideal.Quotient.mk I (complexCircuitDerivative d i (X n)) = _
  rw [complexCircuitDerivative,mkDerivation_X]
  rfl

theorem component_euler_column (n : Fin 17) :
    componentEulerDerivative component (Ideal.Quotient.mkₐ ℂ I (X n)) =
      Ideal.Quotient.mkₐ ℂ I (eulerRows n) := by
  change Ideal.Quotient.mk I (complexStateEuler (X n)) = _
  rw [state_euler_coordinate]
  change Ideal.Quotient.mk I (cylinderWeight n • (X n : StateRing)) =
    Ideal.Quotient.mk I (C (cylinderWeight n : ℂ) * X n)
  rw [nsmul_eq_mul,map_natCast]

theorem component_bracket_rows (i j : Fin 3) (f : Q) :
    ⁅componentFrameDerivative component i,componentFrameDerivative component j⁆ f =
      ∑ k, Ideal.Quotient.mkₐ ℂ I (bracketRow X i j k) * componentFrameDerivative component k f := by
  rw [component_frame_bracket]
  simp only [circuit_bracket]
  rfl

theorem component_augmented_columns :
    spatialEulerMatrix component =
      (withEuler (circuitColumns d) eulerRows).map (Ideal.Quotient.mkₐ ℂ I) := by
  ext n k
  cases k with
  | none => exact component_euler_column component n
  | some j =>
    exact congrArg (fun M : Matrix (Fin 17) (Fin 3) Q => M n j) (component_columns component)

theorem component_matrix_at {x : Fin 17 → ℂ} (χ : Q →ₐ[ℂ] ℂ) (ev : ∀ p, χ (Ideal.Quotient.mkₐ ℂ I p) = eval x p) :
    (spatialMatrix component).map χ = (circuitColumns d).map (eval x) ∧
    (spatialEulerMatrix component).map χ =
      withEuler ((circuitColumns d).map (eval x)) (jetEuler x) := by
  rw [component_columns,component_augmented_columns,← withEuler_evaluation]
  constructor <;> ext i j <;> exact ev _

end Ericksen.AppendixJ.Integration
