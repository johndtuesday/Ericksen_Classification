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

def l0_12 (_m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  p*a*z 14

theorem read_l0_12 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    gradientLin s u a z 0 3 = l0_12 m p a z := by
  simp only [gradientLin]
  unfold l0_12
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  have unit4 := mul_inv_cancel₀ d.hd
  linear_combination
    (p*m*a*((m + 1)⁻¹)*z 14 + p*a*((m + 1)⁻¹)*z 14) * unit0 +
    (p*a*z 14) * unit2 +
    (p*m^2*a*(m⁻¹)*((m + 1)⁻¹)*z 14 + p*m*a*(m⁻¹)*((m + 1)⁻¹)*z 14) * unit4

def l0_13 (_m : ℂ) (_p : ℂ) (_a : ℂ) (z : V) : ℂ :=
  2*z 13

theorem read_l0_13 (_d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    gradientLin s u a z 0 4 = l0_13 m p a z := by
  rfl

def l0_14 (m : ℂ) (_p : ℂ) (a : ℂ) (z : V) : ℂ :=
  a*z 12 + 1/2*(m⁻¹)*z 16 + 1/2*z 16

theorem read_l0_14 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    gradientLin s u a z 0 5 = l0_14 m p a z := by
  simp only [gradientLin]
  unfold l0_14
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit4 := mul_inv_cancel₀ d.hd
  linear_combination
    (1/2*z 16) * unit0 +
    (1/2*m*(m⁻¹)*z 16 + 1/2*(m⁻¹)*z 16) * unit4

def l1_0 (_m : ℂ) (_p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -2*a*z 0

theorem read_l1_0 (_d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    bracketLin s u a z 1 0 = l1_0 m p a z := by
  rfl

def l1_1 (_m : ℂ) (_p : ℂ) (_a : ℂ) (z : V) : ℂ :=
  z 9

theorem read_l1_1 (_d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    bracketLin s u a z 1 1 = l1_1 m p a z := by
  rfl

def l1_2 (m : ℂ) (_p : ℂ) (a : ℂ) (z : V) : ℂ :=
  2*m*a*z 4 + 2*m*z 7 + 2*m*z 11 + 2*a*z 4 + 2*z 7 + 2*z 11

theorem read_l1_2 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    bracketLin s u a z 1 2 = l1_2 m p a z := by
  simp only [bracketLin]
  unfold l1_2
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit4 := mul_inv_cancel₀ d.hd
  linear_combination
    (2*m*a*z 4 + 2*m*z 7 + 2*m*z 11 + 2*a*z 4 + 2*z 7 + 2*z 11) * unit0 +
    (2*m^2*a*(m⁻¹)*z 4 + 2*m^2*(m⁻¹)*z 7 + 2*m^2*(m⁻¹)*z 11 + 2*m*a*(m⁻¹)*z 4 + 2*m*(m⁻¹)*z 7 + 2*m*(m⁻¹)*z
    11) * unit4

end
end Ericksen.AppendixJ.Transverse
