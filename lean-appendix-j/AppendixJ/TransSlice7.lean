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

def slice7 (m p a : ℂ) (y : F) : ℂ :=
  -6*m*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 2*y 5 - 2*m*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 4*y 5 + 20*m*(a⁻¹)*y 2*y 3 +
    20*m*(a⁻¹)*y 3*y 4 + 4*m*(a⁻¹)*y 4*y 5 + 12*a*(m⁻¹)*y 4*y 5 + 24*a*y 3*y 4 + 12*a*y 4*y 5 +
    2*(m⁻¹)^2*(p⁻¹)*((p*a^2 - 1)⁻¹)*y 1*y 5 + 2*(m⁻¹)^2*(p⁻¹)*y 1*y 5 + 2*(m⁻¹)^2*((p*a^2 - 1)⁻¹)*y 1*y
    5 + 2*(m⁻¹)^2*y 1*y 5 - 6*(m⁻¹)*(p⁻¹)*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 4*y 5 - 6*(m⁻¹)*(p⁻¹)*(a⁻¹)*y 4*y 5 +
    4*(m⁻¹)*(p⁻¹)*((p*a^2 - 1)⁻¹)*y 1*y 5 + 4*(m⁻¹)*(p⁻¹)*y 1*y 5 + 2*(m⁻¹)*((p*a^2 - 1)⁻¹)*y 1*y 5 -
    2*(m⁻¹)*((p*a^2 - 1)⁻¹)*y 5*y 6 + 8*(m⁻¹)*y 1*y 5 + 4*(m⁻¹)*y 5*y 6 - 6*(p⁻¹)*(a⁻¹)*((p*a^2 -
    1)⁻¹)*y 4*y 5 - 6*(p⁻¹)*(a⁻¹)*y 4*y 5 + 2*(p⁻¹)*((p*a^2 - 1)⁻¹)*y 1*y 5 + 2*(p⁻¹)*y 1*y 5 -
    6*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 2*y 5 - 2*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 4*y 5 + 4*(a⁻¹)*y 4*y 5 - 2*((p*a^2 -
    1)⁻¹)*y 5*y 6 - 2*y 0*y 5 - 16*y 1*y 3 + 6*y 1*y 5 + 8*y 3*y 6 + 4*y 5*y 6

theorem evaluate7 (hm : m ≠ 0) (hp : p ≠ 0) (ha : a ≠ 0) (hr : p*a^2-1 ≠ 0) (y : F) :
    q7 m p a (displacement m p a y) = slice7 m p a y := by
  simp [q7,slice7,displacement,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ hm
  have unit1 := mul_inv_cancel₀ hp
  have unit5 := mul_inv_cancel₀ ha
  have unit6 := mul_inv_cancel₀ hr
  linear_combination
    (-12*p*m*a^3*(a⁻¹)^2*((p*a^2 - 1)⁻¹)*y 2*y 5 - 12*p*m*a^3*(a⁻¹)^2*((p*a^2 - 1)⁻¹)*y 4*y 5 +
    4*p*m*a*((p*a^2 - 1)⁻¹)*y 4*y 5 - 36*p*a^5*(a⁻¹)^2*((p*a^2 - 1)⁻¹)*y 4*y 5 -
    12*p*a^4*(a⁻¹)^2*((p*a^2 - 1)⁻¹)*y 1*y 5 - 12*p*a^4*(a⁻¹)^2*((p*a^2 - 1)⁻¹)*y 5*y 6 -
    12*p*a^3*(a⁻¹)^2*((p*a^2 - 1)⁻¹)*y 2*y 5 - 12*p*a^3*(a⁻¹)^2*((p*a^2 - 1)⁻¹)*y 4*y 5 +
    18*p*a^3*((p*a^2 - 1)⁻¹)*y 4*y 5 + 2*p*a^2*(m⁻¹)*((p*a^2 - 1)⁻¹)*y 1*y 5 + 16*p*a^2*((p*a^2 -
    1)⁻¹)*y 1*y 5 + 6*p*a^2*((p*a^2 - 1)⁻¹)*y 5*y 6 + 4*p*a*((p*a^2 - 1)⁻¹)*y 4*y 5 +
    6*m*a*(a⁻¹)^2*((p*a^2 - 1)⁻¹)*y 2*y 5 + 6*m*a*(a⁻¹)^2*((p*a^2 - 1)⁻¹)*y 4*y 5 +
    18*a^3*(a⁻¹)^2*((p*a^2 - 1)⁻¹)*y 4*y 5 + 2*a^2*(m⁻¹)*((p*a^2 - 1)⁻¹)*y 1*y 5 + 6*a^2*(a⁻¹)^2*((p*a^2
    - 1)⁻¹)*y 1*y 5 + 6*a^2*(a⁻¹)^2*((p*a^2 - 1)⁻¹)*y 5*y 6 + 2*a^2*((p*a^2 - 1)⁻¹)*y 1*y 5 +
    6*a*(a⁻¹)^2*((p*a^2 - 1)⁻¹)*y 2*y 5 + 6*a*(a⁻¹)^2*((p*a^2 - 1)⁻¹)*y 4*y 5 + 12*a*(a⁻¹)^2*y 2*y 5 +
    12*a*(a⁻¹)^2*y 4*y 5 - 6*a*((p*a^2 - 1)⁻¹)*y 4*y 5 - 10*((p*a^2 - 1)⁻¹)*y 1*y 5 - 2*((p*a^2 -
    1)⁻¹)*y 5*y 6) * unit0 +
    (-2*a^2*(m⁻¹)^2*((p*a^2 - 1)⁻¹)*y 1*y 5 + 6*a^2*(m⁻¹)*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 4*y 5 - 4*a^2*(m⁻¹)*((p*a^2
    - 1)⁻¹)*y 1*y 5 + 6*a^2*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 4*y 5 - 2*a^2*((p*a^2 - 1)⁻¹)*y 1*y 5) * unit1 +
    (-12*p*m*a^2*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 2*y 5 - 12*p*m*a^2*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 4*y 5 - 4*p*m*a*((p*a^2 -
    1)⁻¹)*y 4*y 5 - 36*p*a^4*(m⁻¹)*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 4*y 5 - 36*p*a^4*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 4*y
    5 - 12*p*a^3*(m⁻¹)*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 1*y 5 - 12*p*a^3*(m⁻¹)*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 5*y 6 -
    36*p*a^3*(m⁻¹)*((p*a^2 - 1)⁻¹)*y 4*y 5 - 12*p*a^3*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 1*y 5 -
    12*p*a^3*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 5*y 6 - 36*p*a^3*((p*a^2 - 1)⁻¹)*y 4*y 5 - 12*p*a^2*(m⁻¹)*((p*a^2 -
    1)⁻¹)*y 1*y 5 - 12*p*a^2*(m⁻¹)*((p*a^2 - 1)⁻¹)*y 5*y 6 - 12*p*a^2*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 2*y 5 -
    12*p*a^2*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 4*y 5 - 12*p*a^2*((p*a^2 - 1)⁻¹)*y 1*y 5 - 12*p*a^2*((p*a^2 -
    1)⁻¹)*y 5*y 6 - 4*p*a*((p*a^2 - 1)⁻¹)*y 4*y 5 + 6*m*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 2*y 5 +
    6*m*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 4*y 5 + 20*m*(a⁻¹)*y 2*y 3 + 12*m*(a⁻¹)*y 2*y 5 + 20*m*(a⁻¹)*y 3*y 4 +
    12*m*(a⁻¹)*y 4*y 5 + 18*a^2*(m⁻¹)*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 4*y 5 + 36*a^2*(m⁻¹)*(a⁻¹)*y 4*y 5 +
    18*a^2*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 4*y 5 + 60*a^2*(a⁻¹)*y 3*y 4 + 36*a^2*(a⁻¹)*y 4*y 5 +
    6*a*(m⁻¹)*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 1*y 5 + 6*a*(m⁻¹)*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 5*y 6 +
    12*a*(m⁻¹)*(a⁻¹)*y 1*y 5 + 12*a*(m⁻¹)*(a⁻¹)*y 5*y 6 + 24*a*(m⁻¹)*((p*a^2 - 1)⁻¹)*y 4*y 5 +
    36*a*(m⁻¹)*y 4*y 5 + 6*a*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 1*y 5 + 6*a*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 5*y 6 +
    20*a*(a⁻¹)*y 1*y 3 + 12*a*(a⁻¹)*y 1*y 5 + 20*a*(a⁻¹)*y 3*y 6 + 12*a*(a⁻¹)*y 5*y 6 + 24*a*((p*a^2 -
    1)⁻¹)*y 4*y 5 + 60*a*y 3*y 4 + 36*a*y 4*y 5 + 6*(m⁻¹)*((p*a^2 - 1)⁻¹)*y 1*y 5 + 6*(m⁻¹)*((p*a^2 -
    1)⁻¹)*y 5*y 6 + 12*(m⁻¹)*y 1*y 5 + 12*(m⁻¹)*y 5*y 6 + 6*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 2*y 5 +
    6*(a⁻¹)*((p*a^2 - 1)⁻¹)*y 4*y 5 + 12*(a⁻¹)*y 2*y 5 + 12*(a⁻¹)*y 4*y 5 + 6*((p*a^2 - 1)⁻¹)*y 1*y 5 +
    6*((p*a^2 - 1)⁻¹)*y 5*y 6 + 20*y 1*y 3 + 12*y 1*y 5 + 20*y 3*y 6 + 12*y 5*y 6) * unit5 +
    (-12*m*(a⁻¹)*y 2*y 5 - 8*m*(a⁻¹)*y 4*y 5 - 18*a*(m⁻¹)*y 4*y 5 - 18*a*y 4*y 5 + 2*(m⁻¹)^2*(p⁻¹)*y 1*y 5 +
    2*(m⁻¹)^2*y 1*y 5 - 6*(m⁻¹)*(p⁻¹)*(a⁻¹)*y 4*y 5 + 4*(m⁻¹)*(p⁻¹)*y 1*y 5 + 6*(m⁻¹)*y 1*y 5 -
    6*(m⁻¹)*y 5*y 6 - 6*(p⁻¹)*(a⁻¹)*y 4*y 5 + 2*(p⁻¹)*y 1*y 5 - 12*(a⁻¹)*y 2*y 5 - 8*(a⁻¹)*y 4*y 5 + 4*y
    1*y 5 - 6*y 5*y 6) * unit6

end
end Ericksen.AppendixJ.Transverse
