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

def slice18 (m p a : ℂ) (y : F) : ℂ :=
  2*m*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 1*y 5 + 2*m*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 5*y 6 + 2*m*(a⁻¹)*y 1*y 5 + 2*m*(a⁻¹)*y
    5*y 6 + 14*m*((p*a^2 - 1)⁻¹)*y 2*y 5 + 12*m*((p*a^2 - 1)⁻¹)*y 4*y 5 - 20*m*y 2*y 3 + 6*m*y 2*y 5 -
    12*m*y 3*y 4 + 6*m*y 4*y 5 - 2*a*y 0*y 5 + 24*a*y 1*y 3 + 8*(m⁻¹)*(p⁻¹)*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 1*y
    5 + 8*(m⁻¹)*(p⁻¹)*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 5*y 6 + 8*(m⁻¹)*(p⁻¹)*(a⁻¹)*y 1*y 5 +
    8*(m⁻¹)*(p⁻¹)*(a⁻¹)*y 5*y 6 + 24*(m⁻¹)*(p⁻¹)*((p*a^2 - 1)⁻¹)*y 4*y 5 + 24*(m⁻¹)*(p⁻¹)*y 4*y 5 +
    8*(p⁻¹)*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 1*y 5 + 8*(p⁻¹)*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 5*y 6 + 8*(p⁻¹)*(a⁻¹)*y 1*y
    5 + 8*(p⁻¹)*(a⁻¹)*y 5*y 6 + 24*(p⁻¹)*((p*a^2 - 1)⁻¹)*y 4*y 5 + 24*(p⁻¹)*y 4*y 5 + 2*(a⁻¹)*((p*a^2 -
    1)⁻¹)*y 1*y 5 + 2*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 5*y 6 + 2*(a⁻¹)*y 1*y 5 + 2*(a⁻¹)*y 5*y 6 + 14*((p*a^2 -
    1)⁻¹)*y 2*y 5 + 12*((p*a^2 - 1)⁻¹)*y 4*y 5 + 6*y 2*y 5 + 6*y 4*y 5

theorem evaluate18 (hm : m ≠ 0) (hp : p ≠ 0) (ha : a ≠ 0) (hr : p*a^2-1 ≠ 0) (y : F) :
    q18 m p a (displacement m p a y) = slice18 m p a y := by
  simp [q18,slice18,displacement,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ hm
  have unit1 := mul_inv_cancel₀ hp
  have unit5 := mul_inv_cancel₀ ha
  have unit6 := mul_inv_cancel₀ hr
  linear_combination
    (8*p*m*a^2*((p*a^2 - 1)⁻¹)*y 2*y 5 + 10*p*m*a^2*((p*a^2 - 1)⁻¹)*y 4*y 5 + 2*p*m*a*((p*a^2 - 1)⁻¹)*y 1*y 5
    + 2*p*m*a*((p*a^2 - 1)⁻¹)*y 5*y 6 - 10*p*a^3*((p*a^2 - 1)⁻¹)*y 1*y 5 + 8*p*a^2*((p*a^2 - 1)⁻¹)*y 2*y
    5 + 10*p*a^2*((p*a^2 - 1)⁻¹)*y 4*y 5 + 2*p*a*((p*a^2 - 1)⁻¹)*y 1*y 5 + 2*p*a*((p*a^2 - 1)⁻¹)*y 5*y 6
    + 4*m*a^2*(a⁻¹)^2*((p*a^2 - 1)⁻¹)*y 2*y 5 + 4*m*a^2*(a⁻¹)^2*((p*a^2 - 1)⁻¹)*y 4*y 5 + 2*m*((p*a^2 -
    1)⁻¹)*y 2*y 5 - 2*m*((p*a^2 - 1)⁻¹)*y 4*y 5 + 12*a^4*(a⁻¹)^2*((p*a^2 - 1)⁻¹)*y 4*y 5 +
    4*a^3*(a⁻¹)^2*((p*a^2 - 1)⁻¹)*y 1*y 5 + 4*a^3*(a⁻¹)^2*((p*a^2 - 1)⁻¹)*y 5*y 6 +
    4*a^2*(a⁻¹)^2*((p*a^2 - 1)⁻¹)*y 2*y 5 + 4*a^2*(a⁻¹)^2*((p*a^2 - 1)⁻¹)*y 4*y 5 + 12*a^2*((p*a^2 -
    1)⁻¹)*y 4*y 5 + 14*a*((p*a^2 - 1)⁻¹)*y 1*y 5 + 4*a*((p*a^2 - 1)⁻¹)*y 5*y 6 + 2*((p*a^2 - 1)⁻¹)*y 2*y
    5 - 2*((p*a^2 - 1)⁻¹)*y 4*y 5) * unit0 +
    (-8*a^2*(m⁻¹)*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 1*y 5 - 8*a^2*(m⁻¹)*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 5*y 6 -
    24*a^2*(m⁻¹)*((p*a^2 - 1)⁻¹)*y 4*y 5 - 8*a^2*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 1*y 5 - 8*a^2*(a⁻¹)*((p*a^2 -
    1)⁻¹)*y 5*y 6 - 24*a^2*((p*a^2 - 1)⁻¹)*y 4*y 5) * unit1 +
    (-2*p*m*a*((p*a^2 - 1)⁻¹)*y 1*y 5 - 2*p*m*a*((p*a^2 - 1)⁻¹)*y 5*y 6 - 2*p*a*((p*a^2 - 1)⁻¹)*y 1*y 5 -
    2*p*a*((p*a^2 - 1)⁻¹)*y 5*y 6 + 4*m*a*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 2*y 5 + 4*m*a*(a⁻¹)*((p*a^2 - 1)⁻¹)*y
    4*y 5 + 4*m*((p*a^2 - 1)⁻¹)*y 2*y 5 + 4*m*((p*a^2 - 1)⁻¹)*y 4*y 5 + 12*a^3*(m⁻¹)*(a⁻¹)*((p*a^2 -
    1)⁻¹)*y 4*y 5 + 12*a^3*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 4*y 5 + 4*a^2*(m⁻¹)*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 1*y 5 +
    4*a^2*(m⁻¹)*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 5*y 6 + 12*a^2*(m⁻¹)*((p*a^2 - 1)⁻¹)*y 4*y 5 +
    4*a^2*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 1*y 5 + 4*a^2*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 5*y 6 + 12*a^2*((p*a^2 - 1)⁻¹)*y
    4*y 5 - 4*a*(m⁻¹)*((p*a^2 - 1)⁻¹)*y 1*y 5 - 4*a*(m⁻¹)*((p*a^2 - 1)⁻¹)*y 5*y 6 + 4*a*(a⁻¹)*((p*a^2 -
    1)⁻¹)*y 2*y 5 + 4*a*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 4*y 5 - 4*a*((p*a^2 - 1)⁻¹)*y 1*y 5 - 4*a*((p*a^2 -
    1)⁻¹)*y 5*y 6 + 4*((p*a^2 - 1)⁻¹)*y 2*y 5 + 4*((p*a^2 - 1)⁻¹)*y 4*y 5) * unit5 +
    (2*m*(a⁻¹)*y 1*y 5 + 2*m*(a⁻¹)*y 5*y 6 + 8*m*y 2*y 5 + 10*m*y 4*y 5 - 10*a*(m⁻¹)*y 1*y 5 - 10*a*y 1*y 5 +
    8*(m⁻¹)*(p⁻¹)*(a⁻¹)*y 1*y 5 + 8*(m⁻¹)*(p⁻¹)*(a⁻¹)*y 5*y 6 + 24*(m⁻¹)*(p⁻¹)*y 4*y 5 + 8*(p⁻¹)*(a⁻¹)*y
    1*y 5 + 8*(p⁻¹)*(a⁻¹)*y 5*y 6 + 24*(p⁻¹)*y 4*y 5 + 2*(a⁻¹)*y 1*y 5 + 2*(a⁻¹)*y 5*y 6 + 8*y 2*y 5 +
    10*y 4*y 5) * unit6

end
end Ericksen.AppendixJ.Transverse
