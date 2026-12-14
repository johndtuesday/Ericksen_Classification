import AppendixJ.TransLinear1
import AppendixJ.TransLinear2
import AppendixJ.TransLinear3
import AppendixJ.TransVelocity1
import AppendixJ.TransVelocity2
import AppendixJ.TransVelocity3
import AppendixJ.TransVelocity4
import AppendixJ.TransVelocity5
import AppendixJ.TransVelocity6
import AppendixJ.TransVelocity7
import AppendixJ.TransVelocity8
import AppendixJ.PencilFlow

namespace Ericksen.AppendixJ.Transverse
open MvPolynomial Jet Section Pivot Normal Quadratic
noncomputable section
set_option maxHeartbeats 26000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 380000
local notation "P" => Poly 17
local notation "V" => Fin 17 → ℂ
local notation "F" => Fin 7 → ℂ
variable {s u m p a : ℂ}

def e0_1 (_m : ℂ) (_p : ℂ) (_a : ℂ) (z : V) : ℂ :=
  2*z 16

theorem read_e0_1 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    varC a z (lastField (metric s u) bx qx tx 0 1) = e0_1 m p a z := by
  rw [end01 d.spec (Normal.forcing d.spec a)]
  simp only [terminalLin]
  unfold e0_1
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]

def e1_1 (_m : ℂ) (_p : ℂ) (a : ℂ) (z : V) : ℂ :=
  -2*a*z 16

theorem read_e1_1 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    varC a z (lastField (metric s u) bx qx tx 1 1) = e1_1 m p a z := by
  rw [end11 d.spec (Normal.forcing d.spec a)]
  simp only [terminalLin]
  unfold e1_1
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]

def e0_0 (_m : ℂ) (_p : ℂ) (a : ℂ) (z : V) : ℂ :=
  2*a^2*z 4 - 2*a*z 3 - a*z 11 + z 10 + 3*z 15

theorem read_e0_0 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    varC a z (lastField (metric s u) bx qx tx 0 0) = e0_0 m p a z := by
  rw [end00 d.spec (Normal.forcing d.spec a)]
  simp only [terminalLin]
  unfold e0_0
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def e1_0 (m : ℂ) (p : ℂ) (a : ℂ) (z : V) : ℂ :=
  2*m*a*z 4 + 2*m*z 7 + 2*m*z 11 + 2*a^2*z 3 + 2*a^2*z 7 - 9*a^2*z 11 - 6*a^2*z 12 - 2*a*(m⁻¹)*z 16 +
    3*a*z 10 + 5*a*z 14 - 7*a*z 15 - 2*a*z 16 - (p⁻¹)*z 12

theorem read_e1_0 (d : Pencil.Data s u m p) (a : ℂ) (z : V) :
    varC a z (lastField (metric s u) bx qx tx 1 0) = e1_0 m p a z := by
  rw [end10 d.spec (Normal.forcing d.spec a)]
  simp only [terminalLin]
  unfold e1_0
  try simp only [show 1-u = -(u-1) by ring, d.den,d.bm,d.dm]
  try simp only [d.es,d.eu]
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  have unit0 := mul_inv_cancel₀ d.hm
  have unit1 := mul_inv_cancel₀ d.hp
  have unit2 := mul_inv_cancel₀ d.jm
  have unit4 := mul_inv_cancel₀ d.hd
  linear_combination
    (-6*((p - m)⁻¹)*m^3*a^2*(p⁻¹)*((m + 1)⁻¹)*z 12 - 12*((p - m)⁻¹)*m^2*a^2*(p⁻¹)*((m + 1)⁻¹)*z 12 + 6*((p -
    m)⁻¹)*m^2*a^2*(p⁻¹)*z 12 + 2*((p - m)⁻¹)*m^2*a^2*z 7 - 9*((p - m)⁻¹)*m^2*a^2*z 11 - ((p -
    m)⁻¹)*m^2*(p⁻¹)*z 12 - 6*((p - m)⁻¹)*m*a^2*(p⁻¹)*((m + 1)⁻¹)*z 12 + 6*((p - m)⁻¹)*m*a^2*(p⁻¹)*z 12 +
    2*((p - m)⁻¹)*m*a^2*z 7 - 9*((p - m)⁻¹)*m*a^2*z 11 - ((p - m)⁻¹)*m*(p⁻¹)*z 12 - 6*p*m*a^2*(p⁻¹)*((m
    + 1)⁻¹)*z 12 - 6*p*a^2*(p⁻¹)*((m + 1)⁻¹)*z 12 - 6*m^2*a^2*(p⁻¹)*((m + 1)⁻¹)*z 12 -
    12*m*a^2*(p⁻¹)*((m + 1)⁻¹)*z 12 + 6*m*a^2*(p⁻¹)*z 12 + 2*m*a^2*z 7 - 9*m*a^2*z 11 - m*(p⁻¹)*z 12 -
    6*a^2*(p⁻¹)*((m + 1)⁻¹)*z 12 + 6*a^2*(p⁻¹)*z 12 + 2*a^2*z 7 - 9*a^2*z 11 - 2*a*z 16 - (p⁻¹)*z 12) * unit0 +
    (-6*m*a^2*((m + 1)⁻¹)*z 12 - 6*a^2*((m + 1)⁻¹)*z 12) * unit1 +
    (-6*((p - m)⁻¹)*m^2*a^2*(p⁻¹)*z 12 - 2*((p - m)⁻¹)*m^2*a^2*z 7 + 9*((p - m)⁻¹)*m^2*a^2*z 11 + ((p -
    m)⁻¹)*m^2*(p⁻¹)*z 12 + 2*((p - m)⁻¹)*m^2*z 7 + 2*((p - m)⁻¹)*m^2*z 11 - 6*((p - m)⁻¹)*m*a^2*(p⁻¹)*z
    12 - 2*((p - m)⁻¹)*m*a^2*z 7 + 9*((p - m)⁻¹)*m*a^2*z 11 + ((p - m)⁻¹)*m*(p⁻¹)*z 12 + 2*((p -
    m)⁻¹)*m*z 7 + 2*((p - m)⁻¹)*m*z 11 - 6*m*a^2*(p⁻¹)*z 12 - 2*m*a^2*z 7 + 9*m*a^2*z 11 + 2*m*a*z 4 +
    m*(p⁻¹)*z 12 + 2*m*z 7 + 2*m*z 11 - 6*a^2*(p⁻¹)*z 12 - 6*a^2*z 12) * unit2 +
    (-6*p*m^2*a^2*(m⁻¹)*(p⁻¹)*((m + 1)⁻¹)*z 12 - 6*p*m*a^2*(m⁻¹)*(p⁻¹)*((m + 1)⁻¹)*z 12 -
    6*m^3*a^2*(m⁻¹)*(p⁻¹)*((m + 1)⁻¹)*z 12 - 12*m^2*a^2*(m⁻¹)*(p⁻¹)*((m + 1)⁻¹)*z 12 +
    6*m^2*a^2*(m⁻¹)*(p⁻¹)*z 12 + 2*m^2*a^2*(m⁻¹)*z 7 - 9*m^2*a^2*(m⁻¹)*z 11 - 2*m^2*a^2*((m + 1)⁻¹)*z 7
    + 9*m^2*a^2*((m + 1)⁻¹)*z 11 + 2*m^2*a*((m + 1)⁻¹)*z 4 - m^2*(m⁻¹)*(p⁻¹)*z 12 + m^2*(p⁻¹)*((m +
    1)⁻¹)*z 12 + 2*m^2*((m + 1)⁻¹)*z 7 + 2*m^2*((m + 1)⁻¹)*z 11 - 6*m*a^2*(m⁻¹)*(p⁻¹)*((m + 1)⁻¹)*z 12 +
    6*m*a^2*(m⁻¹)*(p⁻¹)*z 12 + 2*m*a^2*(m⁻¹)*z 7 - 9*m*a^2*(m⁻¹)*z 11 - 2*m*a^2*((m + 1)⁻¹)*z 7 +
    9*m*a^2*((m + 1)⁻¹)*z 11 - 2*m*a*(m⁻¹)*z 16 + 2*m*a*((m + 1)⁻¹)*z 4 - m*(m⁻¹)*(p⁻¹)*z 12 +
    m*(p⁻¹)*((m + 1)⁻¹)*z 12 + 2*m*((m + 1)⁻¹)*z 7 + 2*m*((m + 1)⁻¹)*z 11 - 2*a*(m⁻¹)*z 16) * unit4

end
end Ericksen.AppendixJ.Transverse
