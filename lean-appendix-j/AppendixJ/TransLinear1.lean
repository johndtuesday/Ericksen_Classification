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

def lift3 (_m : ℂ) (_p : ℂ) (a : ℂ) (z : V) : ℂ :=
  a^2*z 4 - a*z 3 - a*z 7 - 2*a*z 11 - a*z 12 + z 6 - 2*z 10

theorem read_lift3 (_d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    forceLin s u a z 3 = lift3 m p a z := by
  first | rfl | (simp only [forceLin,lift3]; ring)

def lift7 (_m : ℂ) (_p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -a^2*z 4 + a*z 3 + a*z 7 + 2*a*z 11 - z 6 + 2*z 10 - z 14

theorem read_lift7 (_d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    forceLin s u a z 7 = lift7 m p a z := by
  first | rfl | (simp only [forceLin,lift7]; ring)

def lift14 (_m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -p*a*z 14

theorem read_lift14 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    forceLin s u a z 14 = lift14 m p a z := by
  simp only [forceLin]
  unfold lift14
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  have unit4 := mul_inv_cancel₀ d.hd
  linear_combination
    (-p*m*a*((m + 1)⁻¹)*z 14 - p*a*((m + 1)⁻¹)*z 14) * unit0 +
    (-p*a*z 14) * unit2 +
    (-p*m^2*a*(m⁻¹)*((m + 1)⁻¹)*z 14 - p*m*a*(m⁻¹)*((m + 1)⁻¹)*z 14) * unit4

def lift17 (_m : ℂ) (_p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -a*z 12

theorem read_lift17 (_d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    forceLin s u a z 17 = lift17 m p a z := by
  rfl

def lift26 (_m : ℂ) (p : ℂ) (_a : ℂ) (z : V) : ℂ :=
  (p⁻¹)*z 12

theorem read_lift26 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    forceLin s u a z 26 = lift26 m p a z := by
  simp only [forceLin]
  unfold lift26
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit2 := mul_inv_cancel₀ d.jm
  have unit4 := mul_inv_cancel₀ d.hd
  linear_combination
    (m*(p⁻¹)*((m + 1)⁻¹)*z 12 + (p⁻¹)*((m + 1)⁻¹)*z 12) * unit0 +
    ((p⁻¹)*z 12) * unit2 +
    (m^2*(m⁻¹)*(p⁻¹)*((m + 1)⁻¹)*z 12 + m*(m⁻¹)*(p⁻¹)*((m + 1)⁻¹)*z 12) * unit4

def lift9 (_m : ℂ) (_p : ℂ) (a : ℂ) (z : V) : ℂ :=
  a^2*z 4 - a*z 3 - 2*a*z 11 - a*z 12 - 2*z 10 + z 14

theorem read_lift9 (_d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    forceLin s u a z 9 = lift9 m p a z := by
  first | rfl | (simp only [forceLin,lift9]; ring)

end
end Ericksen.AppendixJ.Transverse
