import AppendixJ.PencilLinear

namespace Ericksen.AppendixJ.Transverse
open MvPolynomial Jet Section Pivot Normal Quadratic
noncomputable section
set_option maxHeartbeats 26000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 380000
local notation "P" => Poly 17
local notation "V" => Fin 17 → ℂ
local notation "F" => Fin 7 → ℂ
variable {s u m p a : ℂ}

def e2_1 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  4*p*a^3*((m + 1)⁻¹)*z 5 - 4*p*a^3*z 5 + 4*p*a^2*((m + 1)⁻¹)*z 8 - 4*p*a^2*z 8 - 2*p*a^2*z 13 + 4*a^3*((m
    + 1)⁻¹)*z 5 - 4*a^3*z 5 + 4*a^2*((m + 1)⁻¹)*z 8 - 4*a^2*z 8 - 2*a^2*z 13 - 4*a*(p⁻¹)*((m + 1)⁻¹)*z 5
    + 4*a*(p⁻¹)*z 5 - 4*a*((m + 1)⁻¹)*z 5 + 4*a*z 5 - 4*(p⁻¹)*((m + 1)⁻¹)*z 8 + 4*(p⁻¹)*z 8 - 2*(p⁻¹)*z
    13 - 4*((m + 1)⁻¹)*z 8 + 4*z 8 - 2*z 13

theorem read_e2_1 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    varC a z (lastField (metric s u) bx qx tx 2 1) = e2_1 m p a z := by
  rw [Pencil.read_v21 d]
  unfold Pencil.v21
  unfold e2_1
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit1 := mul_inv_cancel₀ d.hp
  have unit2 := mul_inv_cancel₀ d.jm
  linear_combination
    (-4*p*m*a^3*((m + 1)⁻¹)*z 5 - 4*p*m*a^2*((m + 1)⁻¹)*z 8 - 2*p*a^2*z 13 - 4*m*a^3*((m + 1)⁻¹)*z 5 -
    4*m*a^2*((m + 1)⁻¹)*z 8 + 4*m*a*((m + 1)⁻¹)*z 5 + 4*m*((m + 1)⁻¹)*z 8 - 2*a^2*z 13 - 2*z 13) * unit1 +
    (-4*p*a^3*z 5 - 4*p*a^2*z 8 - 4*a^3*z 5 - 4*a^2*z 8 + 4*a*(p⁻¹)*z 5 + 4*a*z 5 + 4*(p⁻¹)*z 8 + 4*z 8) * unit2

end
end Ericksen.AppendixJ.Transverse
