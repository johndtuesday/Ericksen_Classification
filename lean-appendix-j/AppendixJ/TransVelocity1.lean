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

def l0_0 (m : ℂ) (_p : ℂ) (a : ℂ) (z : V) : ℂ :=
  2*a*z 1 + a*z 5 + 1/2*(m⁻¹)*z 13 + 2*z 0 - z 8 + z 9 + 1/2*z 13

theorem read_l0_0 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    bracketLin s u a z 0 0 = l0_0 m p a z := by
  simp only [bracketLin]
  unfold l0_0
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit4 := mul_inv_cancel₀ d.hd
  linear_combination
    (1/2*z 13) * unit0 +
    (1/2*m*(m⁻¹)*z 13 + 1/2*(m⁻¹)*z 13) * unit4

def l0_1 (_m : ℂ) (_p : ℂ) (_a : ℂ) (z : V) : ℂ :=
  2*z 1

theorem read_l0_1 (_d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    bracketLin s u a z 0 1 = l0_1 m p a z := by
  rfl

def l0_2 (m : ℂ) (_p : ℂ) (a : ℂ) (z : V) : ℂ :=
  2*a*(m⁻¹)*z 3 + 2*a*z 3 + 2*(m⁻¹)*z 6 + 2*(m⁻¹)*z 10 + 2*z 6 + 2*z 10

theorem read_l0_2 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    bracketLin s u a z 0 2 = l0_2 m p a z := by
  simp only [bracketLin]
  unfold l0_2
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit4 := mul_inv_cancel₀ d.hd
  linear_combination
    (2*a*z 3 + 2*z 6 + 2*z 10) * unit0 +
    (2*m*a*(m⁻¹)*z 3 + 2*m*(m⁻¹)*z 6 + 2*m*(m⁻¹)*z 10 + 2*a*(m⁻¹)*z 3 + 2*(m⁻¹)*z 6 + 2*(m⁻¹)*z 10) * unit4

def l0_3 (_m : ℂ) (_p : ℂ) (a : ℂ) (z : V) : ℂ :=
  a*z 4 + z 3 + z 11 + z 12

theorem read_l0_3 (_d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    bracketLin s u a z 0 3 = l0_3 m p a z := by
  first | rfl | (simp only [bracketLin,l0_3]; ring)

def l0_4 (m : ℂ) (_p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -2*a*(m⁻¹)*z 3 - 2*(m⁻¹)*z 6 - 2*(m⁻¹)*z 10 + 2*z 4

theorem read_l0_4 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    bracketLin s u a z 0 4 = l0_4 m p a z := by
  simp only [bracketLin]
  unfold l0_4
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit2 := mul_inv_cancel₀ d.jm
  have unit4 := mul_inv_cancel₀ d.hd
  linear_combination
    (-2*a*(m⁻¹)*z 3 - 2*(m⁻¹)*z 6 - 2*(m⁻¹)*z 10) * unit2 +
    (-2*m*a*(m⁻¹)*((m + 1)⁻¹)*z 3 - 2*m*(m⁻¹)*((m + 1)⁻¹)*z 6 - 2*m*(m⁻¹)*((m + 1)⁻¹)*z 10 - 2*a*(m⁻¹)*((m +
    1)⁻¹)*z 3 - 2*(m⁻¹)*((m + 1)⁻¹)*z 6 - 2*(m⁻¹)*((m + 1)⁻¹)*z 10) * unit4

def l0_5 (_m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  p*a*z 8

theorem read_l0_5 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    bracketLin s u a z 0 5 = l0_5 m p a z := by
  simp only [bracketLin]
  unfold l0_5
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  have unit4 := mul_inv_cancel₀ d.hd
  linear_combination
    (p*m*a*((m + 1)⁻¹)*z 8 + p*a*((m + 1)⁻¹)*z 8) * unit0 +
    (p*a*z 8) * unit2 +
    (p*m^2*a*(m⁻¹)*((m + 1)⁻¹)*z 8 + p*m*a*(m⁻¹)*((m + 1)⁻¹)*z 8) * unit4

end
end Ericksen.AppendixJ.Transverse
