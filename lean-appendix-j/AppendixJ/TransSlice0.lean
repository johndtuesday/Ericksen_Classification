import AppendixJ.TransForms

namespace Ericksen.AppendixJ.Transverse
open MvPolynomial Section
noncomputable section
set_option maxHeartbeats 26000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 380000
local notation "P" => Poly 17
local notation "V" => Fin 17 → ℂ
local notation "F" => Fin 7 → ℂ
variable {s u m p a : ℂ}

def slice0 (m p a : ℂ) (y : F) : ℂ :=
  -4*m*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 2*y 5 - 2*m*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 4*y 5 - 2*m*(a⁻¹)*y 2*y 5 -
    6*(m⁻¹)*(p⁻¹)*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 4*y 5 - 6*(m⁻¹)*(p⁻¹)*(a⁻¹)*y 4*y 5 - 2*(m⁻¹)*((p*a^2 -
    1)⁻¹)*y 1*y 5 - 2*(m⁻¹)*((p*a^2 - 1)⁻¹)*y 5*y 6 - 6*(p⁻¹)*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 4*y 5 -
    6*(p⁻¹)*(a⁻¹)*y 4*y 5 - 4*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 2*y 5 - 2*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 4*y 5 -
    2*(a⁻¹)*y 2*y 5 - 2*((p*a^2 - 1)⁻¹)*y 1*y 5 - 2*((p*a^2 - 1)⁻¹)*y 5*y 6 - 4*y 1*y 3

theorem evaluate0 (hm : m ≠ 0) (hp : p ≠ 0) (ha : a ≠ 0) (hr : p*a^2-1 ≠ 0) (y : F) :
    q0 m p a (displacement m p a y) = slice0 m p a y := by
  simp [q0,slice0,displacement,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ hm
  have unit1 := mul_inv_cancel₀ hp
  have unit5 := mul_inv_cancel₀ ha
  have unit6 := mul_inv_cancel₀ hr
  linear_combination
    (-2*p*m*a*((p*a^2 - 1)⁻¹)*y 2*y 5 + 2*p*a^2*((p*a^2 - 1)⁻¹)*y 1*y 5 - 2*p*a*((p*a^2 - 1)⁻¹)*y 2*y 5 -
    2*m*a*(a⁻¹)^2*((p*a^2 - 1)⁻¹)*y 2*y 5 - 2*m*a*(a⁻¹)^2*((p*a^2 - 1)⁻¹)*y 4*y 5 -
    6*a^3*(a⁻¹)^2*((p*a^2 - 1)⁻¹)*y 4*y 5 - 2*a^2*(a⁻¹)^2*((p*a^2 - 1)⁻¹)*y 1*y 5 -
    2*a^2*(a⁻¹)^2*((p*a^2 - 1)⁻¹)*y 5*y 6 - 2*a*(a⁻¹)^2*((p*a^2 - 1)⁻¹)*y 2*y 5 - 2*a*(a⁻¹)^2*((p*a^2 -
    1)⁻¹)*y 4*y 5 - 2*((p*a^2 - 1)⁻¹)*y 1*y 5) * unit0 +
    (6*a^2*(m⁻¹)*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 4*y 5 + 6*a^2*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 4*y 5) * unit1 +
    (2*p*m*a*((p*a^2 - 1)⁻¹)*y 2*y 5 + 2*p*a*((p*a^2 - 1)⁻¹)*y 2*y 5 - 2*m*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 2*y 5 -
    2*m*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 4*y 5 - 6*a^2*(m⁻¹)*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 4*y 5 - 6*a^2*(a⁻¹)*((p*a^2
    - 1)⁻¹)*y 4*y 5 - 2*a*(m⁻¹)*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 1*y 5 - 2*a*(m⁻¹)*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 5*y 6
    - 2*a*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 1*y 5 - 2*a*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 5*y 6 - 2*(m⁻¹)*((p*a^2 - 1)⁻¹)*y
    1*y 5 - 2*(m⁻¹)*((p*a^2 - 1)⁻¹)*y 5*y 6 - 2*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 2*y 5 - 2*(a⁻¹)*((p*a^2 -
    1)⁻¹)*y 4*y 5 - 2*((p*a^2 - 1)⁻¹)*y 1*y 5 - 2*((p*a^2 - 1)⁻¹)*y 5*y 6) * unit5 +
    (-2*m*(a⁻¹)*y 2*y 5 - 6*(m⁻¹)*(p⁻¹)*(a⁻¹)*y 4*y 5 + 2*(m⁻¹)*y 1*y 5 - 6*(p⁻¹)*(a⁻¹)*y 4*y 5 - 2*(a⁻¹)*y
    2*y 5 + 2*y 1*y 5) * unit6

end
end Ericksen.AppendixJ.Transverse
