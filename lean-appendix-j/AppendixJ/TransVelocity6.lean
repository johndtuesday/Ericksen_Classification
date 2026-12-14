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

def l2_0 (_m : ℂ) (_p : ℂ) (_a : ℂ) (z : V) : ℂ :=
  z 10

theorem read_l2_0 (_d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    bracketLin s u a z 2 0 = l2_0 m p a z := by
  rfl

def l2_1 (_m : ℂ) (_p : ℂ) (_a : ℂ) (z : V) : ℂ :=
  z 11

theorem read_l2_1 (_d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    bracketLin s u a z 2 1 = l2_1 m p a z := by
  rfl

def l2_3 (_m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  p*a*z 8 + a*z 8

theorem read_l2_3 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    bracketLin s u a z 2 3 = l2_3 m p a z := by
  simp only [bracketLin]
  unfold l2_3
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  have unit4 := mul_inv_cancel₀ d.hd
  linear_combination
    (p*m*a*((m + 1)⁻¹)*z 8 + p*a*((m + 1)⁻¹)*z 8 + m*a*((m + 1)⁻¹)*z 8 + a*((m + 1)⁻¹)*z 8) * unit0 +
    (p*a*z 8 + a*z 8) * unit2 +
    (p*m^2*a*(m⁻¹)*((m + 1)⁻¹)*z 8 + p*m*a*(m⁻¹)*((m + 1)⁻¹)*z 8 + m^2*a*(m⁻¹)*((m + 1)⁻¹)*z 8 +
    m*a*(m⁻¹)*((m + 1)⁻¹)*z 8) * unit4

def l2_4 (m : ℂ) (_p : ℂ) (_a : ℂ) (z : V) : ℂ :=
  (m⁻¹)*z 13

theorem read_l2_4 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    bracketLin s u a z 2 4 = l2_4 m p a z := by
  simp only [bracketLin]
  unfold l2_4
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit2 := mul_inv_cancel₀ d.jm
  have unit4 := mul_inv_cancel₀ d.hd
  linear_combination
    ((m⁻¹)*z 13) * unit2 +
    (m*(m⁻¹)*((m + 1)⁻¹)*z 13 + (m⁻¹)*((m + 1)⁻¹)*z 13) * unit4

def l2_5 (_m : ℂ) (_p : ℂ) (_a : ℂ) (z : V) : ℂ :=
  z 12

theorem read_l2_5 (_d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    bracketLin s u a z 2 5 = l2_5 m p a z := by
  rfl

def l2_6 (_m : ℂ) (_p : ℂ) (_a : ℂ) (z : V) : ℂ :=
  z 13

theorem read_l2_6 (_d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    bracketLin s u a z 2 6 = l2_6 m p a z := by
  rfl

end
end Ericksen.AppendixJ.Transverse
