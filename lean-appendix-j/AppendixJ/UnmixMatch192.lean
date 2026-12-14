import AppendixJ.EndptEntry
import AppendixJ.UnmixSpatial2_37
import AppendixJ.UnmixCondition0
import AppendixJ.UnmixSpatial0_0
import AppendixJ.UnmixLower
import AppendixJ.UnmixDefect52

namespace Ericksen.AppendixJ.Unmixed
open MvPolynomial Jet Section Pivot Normal Quadratic Minus
noncomputable section
set_option maxHeartbeats 42000000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ
variable {s u h : ℂ}

variable (spec : Angle.Simple s u) (e : Pivot.scale s u = h)
include spec e

def block192 (h s : ℂ) (z : V) : ℂ :=
      (((((-64*h-64*s+64)/((h-1)^(2:ℕ))*z 0*z 4 +
      ((256*h+256*s-256)/(h-1)*z 0*z 6 +
      (64*h+64*s-64)/(h-1)*z 0*z 10)) +
      (((-8*h-8*s+8)/(h-1)*z 0*z 14 +
      (12*h^(2:ℕ)+12*h*s-12*h)/(h-1)*z 0*z 16) +
      ((8*h+8*s-8)/((h-1)^(2:ℕ))*z 1*z 7 +
      (8*h+8*s-8)/((h-1)^(2:ℕ))*z 1*z 11))) +
      ((((-8*h^(2:ℕ)-12*h*s+12*h-4*s^(2:ℕ)+8*s-4)/(h*s)*z 2*z 8 +
      (4*h^(2:ℕ)+6*h*s-6*h+2*s^(2:ℕ)-4*s+2)/(s)*z 2*z 13) +
      ((-16*h-16*s+16)/(s)*z 3*z 5 +
      (-32*h^(3:ℕ)-32*h^(2:ℕ)*s+96*h^(2:ℕ)+88*h*s-96*h+24*s^(2:ℕ)-56*s+32)/(s*(h-1)^(2:ℕ))*z 4*z 8)) +
      (((-64*h-64*s+64)/((h-1)^(2:ℕ))*z 4*z 9 +
      (16*h^(4:ℕ)+16*h^(3:ℕ)*s-48*h^(3:ℕ)-44*h^(2:ℕ)*s+48*h^(2:ℕ)-12*h*s^(2:ℕ)+28*h*s-16*h)/(s*(h-1)^(2:ℕ))*z 4*z 13) +
      ((16*h^(3:ℕ)+20*h^(2:ℕ)*s-44*h^(2:ℕ)+4*h*s^(2:ℕ)-60*h*s+40*h-28*s^(2:ℕ)+40*s-12)/(s*(h-1)^(2:ℕ))*z 5*z 7 +
      (-16*h^(3:ℕ)-12*h^(2:ℕ)*s+52*h^(2:ℕ)+4*h*s^(2:ℕ)+4*h*s-56*h-28*s^(2:ℕ)+8*s+20)/(s*(h-1)^(2:ℕ))*z 5*z 11)))) +
      ((((8*h+8*s-8)/(s)*z 5*z 12 +
      ((16*h^(3:ℕ)+24*h^(2:ℕ)*s-40*h^(2:ℕ)+8*h*s^(2:ℕ)-136*h*s+32*h-104*s^(2:ℕ)+112*s-8)/(s*(h-1))*z 6*z 8 +
      (256*h+256*s-256)/(h-1)*z 6*z 9)) +
      (((-8*h^(4:ℕ)-12*h^(3:ℕ)*s+20*h^(3:ℕ)-4*h^(2:ℕ)*s^(2:ℕ)+76*h^(2:ℕ)*s-16*h^(2:ℕ)+60*h*s^(2:ℕ)-64*h*s+4*h)/(s*(h-1))*z 6*z 13 +
      (16*h^(3:ℕ)+24*h^(2:ℕ)*s-40*h^(2:ℕ)+8*h*s^(2:ℕ)-64*h*s+32*h-32*s^(2:ℕ)+40*s-8)/(s*(h-1))*z 8*z 10) +
      ((-32*h-32*s+32)/(h-1)*z 8*z 14 +
      (8*h+8*s-8)/(h-1)*z 8*z 15))) +
      ((((4*h^(2:ℕ)+6*h*s-2*h+2*s-2)/(h-1)*z 8*z 16 +
      (64*h+64*s-64)/(h-1)*z 9*z 10) +
      ((-8*h-8*s+8)/(h-1)*z 9*z 14 +
      (12*h^(2:ℕ)+12*h*s-12*h)/(h-1)*z 9*z 16)) +
      (((-8*h^(4:ℕ)-12*h^(3:ℕ)*s+20*h^(3:ℕ)-4*h^(2:ℕ)*s^(2:ℕ)+40*h^(2:ℕ)*s-16*h^(2:ℕ)+24*h*s^(2:ℕ)-28*h*s+4*h)/(s*(h-1))*z 10*z 13 +
      (-4*h^(2:ℕ)+2*h*s+10*h+6*s-6)/(h-1)*z 13*z 14) +
      ((4*h^(2:ℕ)+4*h*s-4*h)/(h-1)*z 13*z 15 +
      (-14*h^(2:ℕ)+3*h*s+17*h)*z 13*z 16)))))

theorem corrected192 (z : V) :
    quad 0 z (Ends.corrected s u 0 192) = block192 h s z := by
  have row192 : quad 0 z (Minus.source s u 192) = Dv2_37 h s z := readDv2_37 spec e z
  have row7 : quad 0 z (Minus.source s u 7) = H0 h s z := readH0 spec e z
  have row79 : quad 0 z (Minus.source s u 79) = Dv0_0 h s z := readDv0_0 spec e z
  have row0 : quad 0 z (Minus.source s u 0) = A0 h s z := readA0 spec e z
  have row52 : quad 0 z (Minus.source s u 52) = M52 h s z := readM52 spec e z
  rw [Ends.corrected,Ends.adjust_map]
  simp only [Ends.adjust,Nat.reduceMod,Function.comp_apply,smul_eq_mul,
    row192, row7, row79, row0, row52]
  simp [block192,Dv2_37,H0,Dv0_0,A0,M52]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

open Radix
omit spec e in
theorem comparison192 {s u : ℝ} (spec : Angle.Simple s u) : Ends.Entry s u 37 := by
  intro z
  change Ends.co (Gap.polynomial [[1,-2,1]]) (Ends.height s u) u *
    quad 0 (Ends.plane (Ends.half s u) z) (Ends.corrected s u 0 192) =
    (-2) * Ends.value (Ends.height s u) u z Ends.q192
  rw [corrected192 spec rfl]
  simp [Ends.co,Ends.value,Ends.q192,Gap.polynomial,Gap.horner,Gap.integer,Form.read,
    Ends.height_cast,Ends.plane,Ends.half,block192]
  generalize e : Pivot.scale (s : ℂ) u = h
  have good : Check.Regular h (s : ℂ) := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference (u : ℂ),flipDifference (s : ℂ)]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
