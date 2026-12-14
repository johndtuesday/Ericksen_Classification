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

theorem coefficient10 (d : Pencil.Data s u m p) :
    ((((s) * ((1))⁻¹ * (((s) - (u)))⁻¹ * ((1) - (u))) / 2) : ℂ) = -1/2*p := by
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  have unit4 := mul_inv_cancel₀ d.hd
  linear_combination
    (-1/2*p*m*((m + 1)⁻¹) - 1/2*p*((m + 1)⁻¹)) * unit0 +
    (-1/2*p) * unit2 +
    (-1/2*p*m^2*(m⁻¹)*((m + 1)⁻¹) - 1/2*p*m*(m⁻¹)*((m + 1)⁻¹)) * unit4

theorem coefficient11 (d : Pencil.Data s u m p) :
    (((((s) - (u)))⁻¹ * (((3 * (s)) / 4) - ((3 * (1)) / 4))) : ℂ) = 3/4*m + 3/4 := by
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit4 := mul_inv_cancel₀ d.hd
  linear_combination
    (3/4*((p - m)⁻¹)*m^2 + 3/4*((p - m)⁻¹)*m + 3/4*m + 3/4) * unit0 +
    (3/4*m^2*(m⁻¹) + 3/4*m*(m⁻¹)) * unit4

theorem coefficient12 (d : Pencil.Data s u m p) :
    ((((s) * ((1))⁻¹ * (((s) - (u)))⁻¹ * ((s) - (1))) / 4) : ℂ) = 1/4*p*(m⁻¹) + 1/4*p := by
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit4 := mul_inv_cancel₀ d.hd
  linear_combination
    (1/4*p*m*(m⁻¹) + 1/4*p*(m⁻¹) + 1/4*p) * unit0 +
    (1/4*p*m^2*(m⁻¹)^2 + 1/4*p*m*(m⁻¹)^2) * unit4

theorem coefficient13 (d : Pencil.Data s u m p) :
    (((((s) - (1)))⁻¹ * (((3 * (1)) / 4) - ((3 * (u)) / 4))) : ℂ) = 3/4*((m + 1)⁻¹) - 3/4 := by
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit2 := mul_inv_cancel₀ d.jm
  have unit4 := mul_inv_cancel₀ d.hd
  linear_combination
    (-3/4*((p - m)⁻¹)*m - 3/4) * unit2 +
    (-3/4*m*((m + 1)⁻¹)) * unit4

theorem coefficient14 (d : Pencil.Data s u m p) :
    ((-((1) * ((u))⁻¹ * (((s) - (1)))⁻¹ * ((s) - (u)))) : ℂ) = -((p + 1)⁻¹) := by
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  have unit4 := mul_inv_cancel₀ d.hd
  linear_combination
    (-m*((m + 1)⁻¹)*((p + 1)⁻¹) - ((m + 1)⁻¹)*((p + 1)⁻¹)) * unit0 +
    (-((p + 1)⁻¹)) * unit2 +
    (-m^2*(m⁻¹)*((m + 1)⁻¹)*((p + 1)⁻¹) - m*(m⁻¹)*((m + 1)⁻¹)*((p + 1)⁻¹)) * unit4

theorem coefficient15 (d : Pencil.Data s u m p) :
    ((((1) * ((u))⁻¹ * (((s) - (1)))⁻¹ * ((1) - (u))) / 4) : ℂ) = -1/4*m*((p + 1)⁻¹) := by
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit2 := mul_inv_cancel₀ d.jm
  have unit4 := mul_inv_cancel₀ d.hd
  linear_combination
    (-1/4*m*((p + 1)⁻¹)) * unit2 +
    (-1/4*m^2*((m + 1)⁻¹)*((p + 1)⁻¹) - 1/4*m*((m + 1)⁻¹)*((p + 1)⁻¹)) * unit4

theorem coefficient16 (d : Pencil.Data s u m p) :
    ((((1) * ((u))⁻¹ * (((s) - (1)))⁻¹ * ((s) - (u))) / 2) : ℂ) = 1/2*((p + 1)⁻¹) := by
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  have unit4 := mul_inv_cancel₀ d.hd
  linear_combination
    (1/2*m*((m + 1)⁻¹)*((p + 1)⁻¹) + 1/2*((m + 1)⁻¹)*((p + 1)⁻¹)) * unit0 +
    (1/2*((p + 1)⁻¹)) * unit2 +
    (1/2*m^2*(m⁻¹)*((m + 1)⁻¹)*((p + 1)⁻¹) + 1/2*m*(m⁻¹)*((m + 1)⁻¹)*((p + 1)⁻¹)) * unit4

theorem coefficient17 (d : Pencil.Data s u m p) :
    ((((u))⁻¹ * (((s) - (1)))⁻¹ * ((((s) ^ 2) / 4) - (((1) * (u)) / 4))) : ℂ) = -1/4*(m⁻¹)*((p + 1)⁻¹) + 1/4*(m⁻¹) + 1/4 := by
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  have unit3 := mul_inv_cancel₀ d.jp
  have unit4 := mul_inv_cancel₀ d.hd
  linear_combination
    (1/4*((p - m)⁻¹)*m^3*(m⁻¹)*((p + 1)⁻¹) + 1/4*((p - m)⁻¹)*m^2*(m⁻¹)*((p + 1)⁻¹) + 1/4*((p - m)⁻¹)*m^2*((p
    + 1)⁻¹) + 1/4*((p - m)⁻¹)*m*((p + 1)⁻¹) + 1/4*p*m*(m⁻¹)*((p + 1)⁻¹) + 1/4*p*(m⁻¹)*((p + 1)⁻¹) +
    1/4*p*((p + 1)⁻¹) + 1/4*m^2*(m⁻¹)*((p + 1)⁻¹) + 1/4*m*(m⁻¹)*((p + 1)⁻¹) + 1/4*m*((p + 1)⁻¹) +
    1/4*((p + 1)⁻¹)) * unit0 +
    (-1/4*((p - m)⁻¹)*m^2*((p + 1)⁻¹) - 1/4*((p - m)⁻¹)*m*((p + 1)⁻¹) - 1/4*m*((p + 1)⁻¹)) * unit2 +
    (1/4*(m⁻¹) + 1/4) * unit3 +
    (1/4*p*m^2*(m⁻¹)^2*((p + 1)⁻¹) + 1/4*p*m*(m⁻¹)^2*((p + 1)⁻¹) + 1/4*m^3*(m⁻¹)^2*((p + 1)⁻¹) +
    1/4*m^2*(m⁻¹)^2*((p + 1)⁻¹) - 1/4*m^2*((m + 1)⁻¹)*((p + 1)⁻¹) - 1/4*m*((m + 1)⁻¹)*((p + 1)⁻¹)) * unit4

theorem coefficient18 (d : Pencil.Data s u m p) :
    (((((s) - (u)))⁻¹ * ((2 * (s)) - (2 * (1)))) : ℂ) = 2*m + 2 := by
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit4 := mul_inv_cancel₀ d.hd
  linear_combination
    (2*((p - m)⁻¹)*m^2 + 2*((p - m)⁻¹)*m + 2*m + 2) * unit0 +
    (2*m^2*(m⁻¹) + 2*m*(m⁻¹)) * unit4

theorem coefficient19 (d : Pencil.Data s u m p) :
    (((((s) - (u)))⁻¹ * ((-(2 * (s))) + (2 * (1)))) : ℂ) = -2*m - 2 := by
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit4 := mul_inv_cancel₀ d.hd
  linear_combination
    (-2*((p - m)⁻¹)*m^2 - 2*((p - m)⁻¹)*m - 2*m - 2) * unit0 +
    (-2*m^2*(m⁻¹) - 2*m*(m⁻¹)) * unit4

end
end Ericksen.AppendixJ.Transverse
