import AppendixJ.PencilChart
import AppendixJ.NormalValues

namespace Ericksen.AppendixJ.Transverse
open MvPolynomial Section Normal
noncomputable section
set_option maxHeartbeats 26000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 380000
local notation "P" => Poly 17
local notation "V" => Fin 17 → ℂ
local notation "F" => Fin 7 → ℂ
variable {s u m p a : ℂ}

def l1_9 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -3*a^2*z 1 - 2*a^2*z 5 - a*(m⁻¹)*z 13 - a*z 0 + 3*a*z 8 - 5*a*z 9 - a*z 13 - (p⁻¹)*z 5

theorem read_l1_9 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    gradientLin s u a z 1 0 = l1_9 m p a z := by
  simp only [gradientLin]
  unfold l1_9
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit1 := mul_inv_cancel₀ d.hp
  have unit2 := mul_inv_cancel₀ d.jm
  have unit4 := mul_inv_cancel₀ d.hd
  linear_combination
    (-2*((p - m)⁻¹)*m^3*a^2*(p⁻¹)*((m + 1)⁻¹)*z 5 - 4*((p - m)⁻¹)*m^2*a^2*(p⁻¹)*((m + 1)⁻¹)*z 5 + 2*((p -
    m)⁻¹)*m^2*a^2*(p⁻¹)*z 5 - ((p - m)⁻¹)*m^2*(p⁻¹)*z 5 - 2*((p - m)⁻¹)*m*a^2*(p⁻¹)*((m + 1)⁻¹)*z 5 +
    2*((p - m)⁻¹)*m*a^2*(p⁻¹)*z 5 - ((p - m)⁻¹)*m*(p⁻¹)*z 5 - 2*p*m*a^2*(p⁻¹)*((m + 1)⁻¹)*z 5 -
    2*p*a^2*(p⁻¹)*((m + 1)⁻¹)*z 5 - 2*m^2*a^2*(p⁻¹)*((m + 1)⁻¹)*z 5 - 4*m*a^2*(p⁻¹)*((m + 1)⁻¹)*z 5 +
    2*m*a^2*(p⁻¹)*z 5 - m*(p⁻¹)*z 5 - 2*a^2*(p⁻¹)*((m + 1)⁻¹)*z 5 + 2*a^2*(p⁻¹)*z 5 - a*z 13 - (p⁻¹)*z 5) * unit0 +
    (-2*m*a^2*((m + 1)⁻¹)*z 5 - 2*a^2*((m + 1)⁻¹)*z 5) * unit1 +
    (-2*((p - m)⁻¹)*m^2*a^2*(p⁻¹)*z 5 + ((p - m)⁻¹)*m^2*(p⁻¹)*z 5 - 2*((p - m)⁻¹)*m*a^2*(p⁻¹)*z 5 + ((p -
    m)⁻¹)*m*(p⁻¹)*z 5 - 2*m*a^2*(p⁻¹)*z 5 + m*(p⁻¹)*z 5 - 2*a^2*(p⁻¹)*z 5 - 2*a^2*z 5) * unit2 +
    (-2*p*m^2*a^2*(m⁻¹)*(p⁻¹)*((m + 1)⁻¹)*z 5 - 2*p*m*a^2*(m⁻¹)*(p⁻¹)*((m + 1)⁻¹)*z 5 -
    2*m^3*a^2*(m⁻¹)*(p⁻¹)*((m + 1)⁻¹)*z 5 - 4*m^2*a^2*(m⁻¹)*(p⁻¹)*((m + 1)⁻¹)*z 5 +
    2*m^2*a^2*(m⁻¹)*(p⁻¹)*z 5 - m^2*(m⁻¹)*(p⁻¹)*z 5 + m^2*(p⁻¹)*((m + 1)⁻¹)*z 5 -
    2*m*a^2*(m⁻¹)*(p⁻¹)*((m + 1)⁻¹)*z 5 + 2*m*a^2*(m⁻¹)*(p⁻¹)*z 5 - m*a*(m⁻¹)*z 13 - m*(m⁻¹)*(p⁻¹)*z 5 +
    m*(p⁻¹)*((m + 1)⁻¹)*z 5 - a*(m⁻¹)*z 13) * unit4

def l1_10 (m : ℂ) (_p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -2*m*a*z 4 - 2*m*z 7 - 2*m*z 11 - 2*a^2*z 3 - a^2*z 7 - a*z 6 - 4*a*z 10

theorem read_l1_10 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    gradientLin s u a z 1 1 = l1_10 m p a z := by
  simp only [gradientLin]
  unfold l1_10
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  have unit4 := mul_inv_cancel₀ d.hd
  linear_combination
    (-((p - m)⁻¹)*m^2*a^2*z 7 - ((p - m)⁻¹)*m*a^2*z 7 - m*a^2*z 7 - a^2*z 7) * unit0 +
    (((p - m)⁻¹)*m^2*a^2*z 7 - 2*((p - m)⁻¹)*m^2*z 7 + ((p - m)⁻¹)*m*a^2*z 7 - 2*((p - m)⁻¹)*m*z 7 + m*a^2*z
    7 - 2*m*a*z 4 - 2*m*z 7 - 2*m*z 11) * unit2 +
    (-m^2*a^2*(m⁻¹)*z 7 + m^2*a^2*((m + 1)⁻¹)*z 7 - 2*m^2*a*((m + 1)⁻¹)*z 4 - 2*m^2*((m + 1)⁻¹)*z 7 -
    2*m^2*((m + 1)⁻¹)*z 11 - m*a^2*(m⁻¹)*z 7 + m*a^2*((m + 1)⁻¹)*z 7 - 2*m*a*((m + 1)⁻¹)*z 4 - 2*m*((m +
    1)⁻¹)*z 7 - 2*m*((m + 1)⁻¹)*z 11) * unit4

def l1_11 (_m : ℂ) (_p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -a*z 7 + z 6 + z 15

theorem read_l1_11 (_d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    gradientLin s u a z 1 2 = l1_11 m p a z := by
  first | rfl | (simp only [gradientLin,l1_11]; ring)

def l1_12 (m : ℂ) (_p : ℂ) (_a : ℂ) (z : V) : ℂ :=
  1/2*(m⁻¹)*z 16 - z 14 + 1/2*z 16

theorem read_l1_12 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    gradientLin s u a z 1 3 = l1_12 m p a z := by
  simp only [gradientLin]
  unfold l1_12
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit4 := mul_inv_cancel₀ d.hd
  linear_combination
    (1/2*z 16) * unit0 +
    (1/2*m*(m⁻¹)*z 16 + 1/2*(m⁻¹)*z 16) * unit4

def l1_13 (_m : ℂ) (_p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -2*a*z 13

theorem read_l1_13 (_d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    gradientLin s u a z 1 4 = l1_13 m p a z := by
  rfl

def l1_14 (_m : ℂ) (p : ℂ) (_a : ℂ) (z : V) : ℂ :=
  -(p⁻¹)*z 12

theorem read_l1_14 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    gradientLin s u a z 1 5 = l1_14 m p a z := by
  simp only [gradientLin]
  unfold l1_14
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  have unit4 := mul_inv_cancel₀ d.hd
  linear_combination
    (-m*(p⁻¹)*((m + 1)⁻¹)*z 12 - (p⁻¹)*((m + 1)⁻¹)*z 12) * unit0 +
    (-(p⁻¹)*z 12) * unit2 +
    (-m^2*(m⁻¹)*(p⁻¹)*((m + 1)⁻¹)*z 12 - m*(m⁻¹)*(p⁻¹)*((m + 1)⁻¹)*z 12) * unit4

end
end Ericksen.AppendixJ.Transverse
