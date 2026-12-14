import AppendixJ.PencilChart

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

theorem coefficient30 (d : Pencil.Data s u m p) :
    (((((s) - (u)))⁻¹ * (((-(3 * (1))) / 4) + ((3 * (u)) / 4))) : ℂ) = 3/4*m := by
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit2 := mul_inv_cancel₀ d.jm
  have unit4 := mul_inv_cancel₀ d.hd
  linear_combination
    (3/4*((p - m)⁻¹)*m^2 + 3/4*((p - m)⁻¹)*m + 3/4*m) * unit2 +
    (3/4*m^2*((m + 1)⁻¹) + 3/4*m*((m + 1)⁻¹)) * unit4

theorem coefficient31 (d : Pencil.Data s u m p) :
    ((((1))⁻¹ * (((s) - (u)))⁻¹ * ((((s) ^ 2) / 4) - (((1) * (u)) / 4))) : ℂ) = 1/4*p*(m⁻¹) + 1/4*p + 1/4 := by
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  have unit4 := mul_inv_cancel₀ d.hd
  linear_combination
    (1/4*((p - m)⁻¹)*m^3*(m⁻¹) + 1/4*((p - m)⁻¹)*m^2*(m⁻¹) + 1/4*((p - m)⁻¹)*m^2 + 1/4*((p - m)⁻¹)*m +
    1/4*p*m*(m⁻¹) + 1/4*p*(m⁻¹) + 1/4*p + 1/4*m^2*(m⁻¹) + 1/4*m*(m⁻¹) + 1/4*m + 1/4) * unit0 +
    (-1/4*((p - m)⁻¹)*m^2 - 1/4*((p - m)⁻¹)*m - 1/4*m) * unit2 +
    (1/4*p*m^2*(m⁻¹)^2 + 1/4*p*m*(m⁻¹)^2 + 1/4*m^3*(m⁻¹)^2 + 1/4*m^2*(m⁻¹)^2 - 1/4*m^2*((m + 1)⁻¹) -
    1/4*m*((m + 1)⁻¹)) * unit4

theorem coefficient32 (d : Pencil.Data s u m p) :
    (((((1) - (u)))⁻¹ * ((-(2 * (s))) + (2 * (u)))) : ℂ) = 2*(m⁻¹) := by
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  have unit4 := mul_inv_cancel₀ d.hd
  linear_combination
    (2*((p - m)⁻¹)*m + 2*((p - m)⁻¹) + 2) * unit0 +
    (-2*((p - m)⁻¹)*m - 2*((p - m)⁻¹) - 2) * unit2 +
    (2*m*(m⁻¹) - 2*m*((m + 1)⁻¹) + 2*(m⁻¹) - 2*((m + 1)⁻¹)) * unit4

theorem coefficient33 (d : Pencil.Data s u m p) :
    (((u) * ((s))⁻¹ * (((1) - (u)))⁻¹ * ((s) - (1))) : ℂ) = -(p⁻¹) - 1 := by
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit1 := mul_inv_cancel₀ d.hp
  have unit2 := mul_inv_cancel₀ d.jm
  have unit4 := mul_inv_cancel₀ d.hd
  linear_combination
    (-p*m*(p⁻¹)*((m + 1)⁻¹) - p*(p⁻¹)*((m + 1)⁻¹) - m*(p⁻¹)*((m + 1)⁻¹) - (p⁻¹)*((m + 1)⁻¹)) * unit0 +
    (-m*((m + 1)⁻¹) - ((m + 1)⁻¹)) * unit1 +
    (-(p⁻¹) - 1) * unit2 +
    (-p*m^2*(m⁻¹)*(p⁻¹)*((m + 1)⁻¹) - p*m*(m⁻¹)*(p⁻¹)*((m + 1)⁻¹) - m^2*(m⁻¹)*(p⁻¹)*((m + 1)⁻¹) -
    m*(m⁻¹)*(p⁻¹)*((m + 1)⁻¹)) * unit4

theorem coefficient34 (d : Pencil.Data s u m p) :
    (((-((u) * ((s))⁻¹ * (((1) - (u)))⁻¹ * ((s) - (u)))) / 4) : ℂ) = 1/4*(p⁻¹)*((m + 1)⁻¹) + 1/4*((m + 1)⁻¹) := by
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit1 := mul_inv_cancel₀ d.hp
  have unit2 := mul_inv_cancel₀ d.jm
  have unit4 := mul_inv_cancel₀ d.hd
  linear_combination
    (1/4*p*m*(p⁻¹)*((m + 1)⁻¹)^2 + 1/4*p*(p⁻¹)*((m + 1)⁻¹)^2 + 1/4*m*(p⁻¹)*((m + 1)⁻¹)^2 + 1/4*(p⁻¹)*((m +
    1)⁻¹)^2) * unit0 +
    (1/4*m*((m + 1)⁻¹)^2 + 1/4*((m + 1)⁻¹)^2) * unit1 +
    (1/4*(p⁻¹)*((m + 1)⁻¹) + 1/4*((m + 1)⁻¹)) * unit2 +
    (1/4*p*m^2*(m⁻¹)*(p⁻¹)*((m + 1)⁻¹)^2 + 1/4*p*m*(m⁻¹)*(p⁻¹)*((m + 1)⁻¹)^2 + 1/4*m^2*(m⁻¹)*(p⁻¹)*((m +
    1)⁻¹)^2 + 1/4*m*(m⁻¹)*(p⁻¹)*((m + 1)⁻¹)^2) * unit4

theorem coefficient35 (d : Pencil.Data s u m p) :
    (((-((u) * ((s))⁻¹ * (((1) - (u)))⁻¹ * ((s) - (1)))) / 2) : ℂ) = 1/2*(p⁻¹) + 1/2 := by
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit1 := mul_inv_cancel₀ d.hp
  have unit2 := mul_inv_cancel₀ d.jm
  have unit4 := mul_inv_cancel₀ d.hd
  linear_combination
    (1/2*p*m*(p⁻¹)*((m + 1)⁻¹) + 1/2*p*(p⁻¹)*((m + 1)⁻¹) + 1/2*m*(p⁻¹)*((m + 1)⁻¹) + 1/2*(p⁻¹)*((m + 1)⁻¹)) * unit0 +
    (1/2*m*((m + 1)⁻¹) + 1/2*((m + 1)⁻¹)) * unit1 +
    (1/2*(p⁻¹) + 1/2) * unit2 +
    (1/2*p*m^2*(m⁻¹)*(p⁻¹)*((m + 1)⁻¹) + 1/2*p*m*(m⁻¹)*(p⁻¹)*((m + 1)⁻¹) + 1/2*m^2*(m⁻¹)*(p⁻¹)*((m + 1)⁻¹) +
    1/2*m*(m⁻¹)*(p⁻¹)*((m + 1)⁻¹)) * unit4

theorem coefficient36 (d : Pencil.Data s u m p) :
    ((((s))⁻¹ * (((1) - (u)))⁻¹ * (((-((s) * (u))) / 4) + (((1) ^ 2) / 4))) : ℂ) = 1/4*m*(p⁻¹) + 1/4*(p⁻¹) + 1/4 := by
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit1 := mul_inv_cancel₀ d.hp
  have unit2 := mul_inv_cancel₀ d.jm
  have unit4 := mul_inv_cancel₀ d.hd
  linear_combination
    (1/4*((p - m)⁻¹)*m^3*(p⁻¹)*((m + 1)⁻¹) + 1/2*((p - m)⁻¹)*m^2*(p⁻¹)*((m + 1)⁻¹) + 1/4*((p -
    m)⁻¹)*m*(p⁻¹)*((m + 1)⁻¹) + 1/4*p*m*(p⁻¹)*((m + 1)⁻¹) + 1/4*p*(p⁻¹)*((m + 1)⁻¹) + 1/4*m^2*(p⁻¹)*((m
    + 1)⁻¹) + 1/2*m*(p⁻¹)*((m + 1)⁻¹) + 1/4*(p⁻¹)*((m + 1)⁻¹)) * unit0 +
    (1/4*m*((m + 1)⁻¹) + 1/4*((m + 1)⁻¹)) * unit1 +
    (1/4*((p - m)⁻¹)*m^2*(p⁻¹) + 1/4*((p - m)⁻¹)*m*(p⁻¹) + 1/4*m*(p⁻¹) + 1/4*(p⁻¹) + 1/4) * unit2 +
    (1/4*p*m^2*(m⁻¹)*(p⁻¹)*((m + 1)⁻¹) + 1/4*p*m*(m⁻¹)*(p⁻¹)*((m + 1)⁻¹) + 1/4*m^3*(m⁻¹)*(p⁻¹)*((m + 1)⁻¹) +
    1/2*m^2*(m⁻¹)*(p⁻¹)*((m + 1)⁻¹) + 1/4*m*(m⁻¹)*(p⁻¹)*((m + 1)⁻¹)) * unit4

theorem coefficient37 (d : Pencil.Data s u m p) :
    (((((1) - (u)))⁻¹ * (((-(3 * (s))) / 4) + ((3 * (u)) / 4))) : ℂ) = 3/4*(m⁻¹) := by
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  have unit4 := mul_inv_cancel₀ d.hd
  linear_combination
    (3/4*((p - m)⁻¹)*m + 3/4*((p - m)⁻¹) + 3/4) * unit0 +
    (-3/4*((p - m)⁻¹)*m - 3/4*((p - m)⁻¹) - 3/4) * unit2 +
    (3/4*m*(m⁻¹) - 3/4*m*((m + 1)⁻¹) + 3/4*(m⁻¹) - 3/4*((m + 1)⁻¹)) * unit4

end
end Ericksen.AppendixJ.Transverse
