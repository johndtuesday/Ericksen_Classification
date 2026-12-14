import Ericksen.CramerDifferentialColumns

namespace Ericksen.Plane.Dilation
noncomputable section
open Polynomial PressureExpr
open scoped Polynomial
set_option maxHeartbeats 800000
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

/-- Exact polynomial in u in column 3 of the cleared Comm residual. -/
theorem certified_comm_column3 (L K p q : ℝ) :
    pressureColumn (pressureComm L K p q) 3=
      C (192*(10*K*L*p + 3*K*p^2 - 60*K*q + 20*L^2*q + 6*L*p*q - 90*p + 9*q^2)) * X^3 + C (-192*(20*K^2*p + 10*K*L*q + 6*K*p*q - 60*L*p + 3*L*q^2 + 9*p^2 - 90*q)) * X^2 := by
  unfold pressureComm;expand_pressure_columns <;> simp only [map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat] <;> ring

/-- Exact polynomial in u in column 2 of the cleared Bochner residual. -/
theorem certified_bochner_column2 (L K p q : ℝ) :
    pressureColumn (pressureBochner L K p q) 2=
      C (48*(10*K*L*p + 9*K*p^2 - 60*K*q + 20*L^2*q + 18*L*p*q - 90*p + 27*q^2)) * X^2 := by
  unfold pressureBochner;expand_pressure_columns <;> simp only [map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat] <;> ring

/-- Exact polynomial in u in column 3 of the cleared Bochner residual. -/
theorem certified_bochner_column3 (L K p q : ℝ) :
    pressureColumn (pressureBochner L K p q) 3=
      C (4608*(5*K*L*p + 4*K*p^2 - 30*K*q + 10*L^2*q + 8*L*p*q - 45*p + 12*q^2)) * X^4 + C (-128*(12*K^2*p + 118*K*L^2*p + 93*K*L*p^2 - 702*K*L*q + 18*K*p*q + 236*L^3*q + 186*L^2*p*q - 1098*L*p + 288*L*q^2 + 27*p^2 - 54*q)) * X^3 + C (128*(62*K^2*L*p + 18*K^2*p^2 - 348*K^2*q + 118*K*L^2*q + 69*K*L*p*q - 522*K*p + 216*K*q^2 - 12*L^2*p - 24*L^2*q^2 + 90*L*p^2 - 18*L*q + 243*p*q)) * X^2 := by
  unfold pressureBochner;expand_pressure_columns <;> simp only [map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat] <;> ring

/-- All three commutator columns before the extraction vanish identically. -/
theorem pressure_comm_initial_zeros (L K p q : ℝ) :
    pressureColumn (pressureComm L K p q) 0=0 ∧ pressureColumn (pressureComm L K p q) 1=0 ∧
    pressureColumn (pressureComm L K p q) 2=0 := by
  refine ⟨?_,?_,?_⟩ <;> unfold pressureComm <;> expand_pressure_columns <;> (try simp only [map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat]) <;> ring

/-- Both Bochner columns preceding the quadratic column vanish identically. -/
theorem pressure_bochner_initial_zeros (L K p q : ℝ) :
    pressureColumn (pressureBochner L K p q) 0=0 ∧ pressureColumn (pressureBochner L K p q) 1=0 := by
  constructor <;> unfold pressureBochner <;> expand_pressure_columns <;> (try simp only [map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat]) <;> ring

end
end Ericksen.Plane.Dilation
