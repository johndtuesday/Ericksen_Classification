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

theorem coefficient0 (d : Pencil.Data s u m p) :
    (((((1) - (u)))⁻¹ * ((-(s)) + (1))) : ℂ) = (m⁻¹) + 1 := by
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit4 := mul_inv_cancel₀ d.hd
  linear_combination
    (((p - m)⁻¹)*m + ((p - m)⁻¹) + 1) * unit0 +
    (m*(m⁻¹) + (m⁻¹)) * unit4

theorem coefficient1 (d : Pencil.Data s u m p) :
    (((((s) - (1)))⁻¹ * (((3 * (s)) / 4) - ((3 * (u)) / 4))) : ℂ) = 3/4*((m + 1)⁻¹) := by
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  have unit4 := mul_inv_cancel₀ d.hd
  linear_combination
    (3/4*((p - m)⁻¹)*m + 3/4) * unit0 +
    (-3/4*((p - m)⁻¹)*m - 3/4) * unit2 +
    (3/4*m*(m⁻¹) - 3/4*m*((m + 1)⁻¹)) * unit4

theorem coefficient2 (d : Pencil.Data s u m p) :
    ((-((s) * ((u))⁻¹ * (((s) - (1)))⁻¹ * ((1) - (u)))) : ℂ) = -((p + 1)⁻¹) + 1 := by
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  have unit3 := mul_inv_cancel₀ d.jp
  have unit4 := mul_inv_cancel₀ d.hd
  linear_combination
    (p*m*((m + 1)⁻¹)*((p + 1)⁻¹) + p*((m + 1)⁻¹)*((p + 1)⁻¹)) * unit0 +
    (p*((p + 1)⁻¹)) * unit2 +
    (1) * unit3 +
    (p*m^2*(m⁻¹)*((m + 1)⁻¹)*((p + 1)⁻¹) + p*m*(m⁻¹)*((m + 1)⁻¹)*((p + 1)⁻¹)) * unit4

theorem coefficient3 (d : Pencil.Data s u m p) :
    ((((u))⁻¹ * (((s) - (1)))⁻¹ * (((-((s) * (u))) / 4) + (((1) ^ 2) / 4))) : ℂ) = -1/4*m*((p + 1)⁻¹) - 1/4 := by
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  have unit3 := mul_inv_cancel₀ d.jp
  have unit4 := mul_inv_cancel₀ d.hd
  linear_combination
    (-1/4*((p - m)⁻¹)*m^3*((m + 1)⁻¹)*((p + 1)⁻¹) - 1/2*((p - m)⁻¹)*m^2*((m + 1)⁻¹)*((p + 1)⁻¹) - 1/4*((p -
    m)⁻¹)*m*((m + 1)⁻¹)*((p + 1)⁻¹) - 1/4*p*m*((m + 1)⁻¹)*((p + 1)⁻¹) - 1/4*p*((m + 1)⁻¹)*((p + 1)⁻¹) -
    1/4*m^2*((m + 1)⁻¹)*((p + 1)⁻¹) - 1/2*m*((m + 1)⁻¹)*((p + 1)⁻¹) - 1/4*((m + 1)⁻¹)*((p + 1)⁻¹)) * unit0 +
    (-1/4*((p - m)⁻¹)*m^2*((p + 1)⁻¹) - 1/4*((p - m)⁻¹)*m*((p + 1)⁻¹) - 1/4*p*((p + 1)⁻¹) - 1/4*m*((p + 1)⁻¹)
    - 1/4*((p + 1)⁻¹)) * unit2 +
    (-1/4) * unit3 +
    (-1/4*p*m^2*(m⁻¹)*((m + 1)⁻¹)*((p + 1)⁻¹) - 1/4*p*m*(m⁻¹)*((m + 1)⁻¹)*((p + 1)⁻¹) - 1/4*m^3*(m⁻¹)*((m +
    1)⁻¹)*((p + 1)⁻¹) - 1/2*m^2*(m⁻¹)*((m + 1)⁻¹)*((p + 1)⁻¹) - 1/4*m*(m⁻¹)*((m + 1)⁻¹)*((p + 1)⁻¹)) * unit4

theorem coefficient4 (d : Pencil.Data s u m p) :
    ((((s) * ((u))⁻¹ * (((s) - (1)))⁻¹ * ((1) - (u))) / 2) : ℂ) = 1/2*((p + 1)⁻¹) - 1/2 := by
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  have unit3 := mul_inv_cancel₀ d.jp
  have unit4 := mul_inv_cancel₀ d.hd
  linear_combination
    (-1/2*p*m*((m + 1)⁻¹)*((p + 1)⁻¹) - 1/2*p*((m + 1)⁻¹)*((p + 1)⁻¹)) * unit0 +
    (-1/2*p*((p + 1)⁻¹)) * unit2 +
    (-1/2) * unit3 +
    (-1/2*p*m^2*(m⁻¹)*((m + 1)⁻¹)*((p + 1)⁻¹) - 1/2*p*m*(m⁻¹)*((m + 1)⁻¹)*((p + 1)⁻¹)) * unit4

theorem coefficient5 (d : Pencil.Data s u m p) :
    ((((s) * ((u))⁻¹ * (((s) - (1)))⁻¹ * ((s) - (u))) / 4) : ℂ) = -1/4*(m⁻¹)*((p + 1)⁻¹) + 1/4*(m⁻¹) := by
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  have unit3 := mul_inv_cancel₀ d.jp
  have unit4 := mul_inv_cancel₀ d.hd
  linear_combination
    (1/4*p*m*(m⁻¹)*((m + 1)⁻¹)*((p + 1)⁻¹) + 1/4*p*(m⁻¹)*((m + 1)⁻¹)*((p + 1)⁻¹) + 1/4*p*((m + 1)⁻¹)*((p +
    1)⁻¹) + 1/4*((m + 1)⁻¹)*((p + 1)⁻¹) - 1/4*((m + 1)⁻¹)) * unit0 +
    (-1/4*(m⁻¹)*((p + 1)⁻¹) + 1/4*(m⁻¹)) * unit2 +
    (1/4*(m⁻¹)*((m + 1)⁻¹) + 1/4*((m + 1)⁻¹)) * unit3 +
    (1/4*p*m^2*(m⁻¹)^2*((m + 1)⁻¹)*((p + 1)⁻¹) + 1/4*p*m*(m⁻¹)^2*((m + 1)⁻¹)*((p + 1)⁻¹)) * unit4

theorem coefficient6 (d : Pencil.Data s u m p) :
    (((((1) - (u)))⁻¹ * ((-(2 * (s))) + (2 * (1)))) : ℂ) = 2*(m⁻¹) + 2 := by
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit4 := mul_inv_cancel₀ d.hd
  linear_combination
    (2*((p - m)⁻¹)*m + 2*((p - m)⁻¹) + 2) * unit0 +
    (2*m*(m⁻¹) + 2*(m⁻¹)) * unit4

theorem coefficient7 (d : Pencil.Data s u m p) :
    (((((1) - (u)))⁻¹ * ((2 * (s)) - (2 * (u)))) : ℂ) = -2*(m⁻¹) := by
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  have unit4 := mul_inv_cancel₀ d.hd
  linear_combination
    (-2*((p - m)⁻¹)*m - 2*((p - m)⁻¹) - 2) * unit0 +
    (2*((p - m)⁻¹)*m + 2*((p - m)⁻¹) + 2) * unit2 +
    (-2*m*(m⁻¹) + 2*m*((m + 1)⁻¹) - 2*(m⁻¹) + 2*((m + 1)⁻¹)) * unit4

theorem coefficient8 (d : Pencil.Data s u m p) :
    ((-((s) * ((1))⁻¹ * (((s) - (u)))⁻¹ * ((1) - (u)))) : ℂ) = p := by
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  have unit4 := mul_inv_cancel₀ d.hd
  linear_combination
    (p*m*((m + 1)⁻¹) + p*((m + 1)⁻¹)) * unit0 +
    (p) * unit2 +
    (p*m^2*(m⁻¹)*((m + 1)⁻¹) + p*m*(m⁻¹)*((m + 1)⁻¹)) * unit4

theorem coefficient9 (d : Pencil.Data s u m p) :
    ((((1))⁻¹ * (((s) - (u)))⁻¹ * (((-((s) * (1))) / 4) + (((u) ^ 2) / 4))) : ℂ) = -1/4*p*((m + 1)⁻¹) + 1/4*p - 1/4*((m + 1)⁻¹) := by
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  have unit4 := mul_inv_cancel₀ d.hd
  linear_combination
    (-1/4*((p - m)⁻¹)*m^2 - 1/4*((p - m)⁻¹)*m - 1/4*m - 1/4) * unit0 +
    (1/4*((p - m)⁻¹)*m^3*((m + 1)⁻¹) + 1/2*((p - m)⁻¹)*m^2*((m + 1)⁻¹) + 1/4*((p - m)⁻¹)*m^2 + 1/4*((p -
    m)⁻¹)*m*((m + 1)⁻¹) + 1/4*((p - m)⁻¹)*m + 1/4*p*m*((m + 1)⁻¹) + 1/4*p + 1/4*m^2*((m + 1)⁻¹) +
    1/2*m*((m + 1)⁻¹) + 1/4*m + 1/4) * unit2 +
    (1/4*p*m^2*((m + 1)⁻¹)^2 + 1/4*p*m*((m + 1)⁻¹)^2 + 1/4*m^3*((m + 1)⁻¹)^2 - 1/4*m^2*(m⁻¹) + 3/4*m^2*((m +
    1)⁻¹)^2 - 1/4*m*(m⁻¹) + 1/2*m*((m + 1)⁻¹)^2) * unit4

end
end Ericksen.AppendixJ.Transverse
