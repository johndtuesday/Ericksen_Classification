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

def l0_6 (_m : ℂ) (_p : ℂ) (_a : ℂ) (z : V) : ℂ :=
  2*z 6

theorem read_l0_6 (_d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    bracketLin s u a z 0 6 = l0_6 m p a z := by
  rfl

def l0_7 (_m : ℂ) (_p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -a*z 4 - z 3 - z 11

theorem read_l0_7 (_d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    bracketLin s u a z 0 7 = l0_7 m p a z := by
  first | rfl | (simp only [bracketLin,l0_7]; ring)

def l0_8 (m : ℂ) (_p : ℂ) (a : ℂ) (z : V) : ℂ :=
  a*z 5 + 1/2*(m⁻¹)*z 13 + 1/2*z 13

theorem read_l0_8 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    bracketLin s u a z 0 8 = l0_8 m p a z := by
  simp only [bracketLin]
  unfold l0_8
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit4 := mul_inv_cancel₀ d.hd
  linear_combination
    (1/2*z 13) * unit0 +
    (1/2*m*(m⁻¹)*z 13 + 1/2*(m⁻¹)*z 13) * unit4

def l0_9 (_m : ℂ) (_p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -a*z 1 + z 0 + 3*z 9

theorem read_l0_9 (_d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    gradientLin s u a z 0 0 = l0_9 m p a z := by
  rfl

def l0_10 (m : ℂ) (_p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -a^2*z 4 + a*z 3 + 2*a*z 11 + a*z 12 + 1/2*(m⁻¹)*z 16 + 2*z 10 - z 14 + z 15 + 1/2*z 16

theorem read_l0_10 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    gradientLin s u a z 0 1 = l0_10 m p a z := by
  simp only [gradientLin]
  unfold l0_10
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit4 := mul_inv_cancel₀ d.hd
  linear_combination
    (1/2*z 16) * unit0 +
    (1/2*m*(m⁻¹)*z 16 + 1/2*(m⁻¹)*z 16) * unit4

def l0_11 (_m : ℂ) (_p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -a*z 4 + z 3 + 2*z 11

theorem read_l0_11 (_d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    gradientLin s u a z 0 2 = l0_11 m p a z := by
  first | rfl | (simp only [gradientLin,l0_11]; ring)

end
end Ericksen.AppendixJ.Transverse
