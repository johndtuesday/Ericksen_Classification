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

def l1_3 (_m : ℂ) (_p : ℂ) (a : ℂ) (z : V) : ℂ :=
  a*z 7 + z 6 + z 10

theorem read_l1_3 (_d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    bracketLin s u a z 1 3 = l1_3 m p a z := by
  first | rfl | (simp only [bracketLin,l1_3]; ring)

def l1_4 (_m : ℂ) (_p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -2*a*z 4

theorem read_l1_4 (_d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    bracketLin s u a z 1 4 = l1_4 m p a z := by
  rfl

def l1_5 (m : ℂ) (_p : ℂ) (_a : ℂ) (z : V) : ℂ :=
  1/2*(m⁻¹)*z 13 - z 8 + 1/2*z 13

theorem read_l1_5 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    bracketLin s u a z 1 5 = l1_5 m p a z := by
  simp only [bracketLin]
  unfold l1_5
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit4 := mul_inv_cancel₀ d.hd
  linear_combination
    (1/2*z 13) * unit0 +
    (1/2*m*(m⁻¹)*z 13 + 1/2*(m⁻¹)*z 13) * unit4

def l1_6 (m : ℂ) (_p : ℂ) (a : ℂ) (z : V) : ℂ :=
  2*m*a*z 4 + 2*m*z 7 + 2*m*z 11 - 2*a*z 6

theorem read_l1_6 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    bracketLin s u a z 1 6 = l1_6 m p a z := by
  simp only [bracketLin]
  unfold l1_6
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit2 := mul_inv_cancel₀ d.jm
  have unit4 := mul_inv_cancel₀ d.hd
  linear_combination
    (2*m*a*z 4 + 2*m*z 7 + 2*m*z 11) * unit2 +
    (2*m^2*a*((m + 1)⁻¹)*z 4 + 2*m^2*((m + 1)⁻¹)*z 7 + 2*m^2*((m + 1)⁻¹)*z 11 + 2*m*a*((m + 1)⁻¹)*z 4 +
    2*m*((m + 1)⁻¹)*z 7 + 2*m*((m + 1)⁻¹)*z 11) * unit4

def l1_7 (_m : ℂ) (_p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -a*z 7 - z 6 - z 10 + z 14

theorem read_l1_7 (_d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    bracketLin s u a z 1 7 = l1_7 m p a z := by
  first | rfl | (simp only [bracketLin,l1_7]; ring)

def l1_8 (_m : ℂ) (p : ℂ) (_a : ℂ) (z : V) : ℂ :=
  -(p⁻¹)*z 5

theorem read_l1_8 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    bracketLin s u a z 1 8 = l1_8 m p a z := by
  simp only [bracketLin]
  unfold l1_8
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  have unit4 := mul_inv_cancel₀ d.hd
  linear_combination
    (-m*(p⁻¹)*((m + 1)⁻¹)*z 5 - (p⁻¹)*((m + 1)⁻¹)*z 5) * unit0 +
    (-(p⁻¹)*z 5) * unit2 +
    (-m^2*(m⁻¹)*(p⁻¹)*((m + 1)⁻¹)*z 5 - m*(m⁻¹)*(p⁻¹)*((m + 1)⁻¹)*z 5) * unit4

end
end Ericksen.AppendixJ.Transverse
