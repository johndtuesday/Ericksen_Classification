import AppendixJ.EndptEntry
import AppendixJ.UnmixSpatial0_33
import AppendixJ.UnmixCondition33
import AppendixJ.UnmixDefect55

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

def block178 (h s : ℂ) (z : V) : ℂ :=
      ((((((80*h+80*s-80)/((h-1)^(2:ℕ))*z 0*z 0 +
      (-56*h-56*s+56)/((h-1)^(2:ℕ))*z 0*z 8) +
      ((160*h+160*s-160)/((h-1)^(2:ℕ))*z 0*z 9 +
      ((24*h^(2:ℕ)+24*h*s-24*h)/((h-1)^(2:ℕ))*z 0*z 13 +
      (-12*h-12*s+12)/(s*(h-1))*z 1*z 5))) +
      (((-12*h-12*s+12)/(h*(h-1)^(2:ℕ))*z 2*z 2 +
      ((24*h+24*s-24)/((h-1)^(2:ℕ))*z 2*z 6 +
      (62*h+62*s-62)/((h-1)^(2:ℕ))*z 2*z 10)) +
      ((10*h+10*s-10)/((h-1)^(2:ℕ))*z 2*z 14 +
      ((-38*h-38*s+38)/((h-1)^(2:ℕ))*z 2*z 15 +
      (-14*h^(2:ℕ)-14*h*s+14*h)/((h-1)^(2:ℕ))*z 2*z 16)))) +
      ((((-4)/(h-1)*z 3*z 3 +
      (-12*h^(2:ℕ)-4*h*s+20*h-8)/((h-1)^(3:ℕ))*z 3*z 7) +
      ((-4*h^(2:ℕ)-4*h*s+4*h)/((h-1)^(3:ℕ))*z 3*z 11 +
      ((24)/(h-1)*z 3*z 12 +
      (-12)/(h-1)*z 4*z 6))) +
      (((-8*h-2*s+6)/((h-1)^(2:ℕ))*z 4*z 10 +
      ((4*h+2*s-2)/((h-1)^(2:ℕ))*z 4*z 14 +
      (-4*h+2*s+6)/((h-1)^(2:ℕ))*z 4*z 15)) +
      ((-h)/(h-1)*z 4*z 16 +
      ((-12*h-12*s+12)/(s*(h-1))*z 5*z 5 +
      (32*h^(2:ℕ)-64*h-12*s+32)/((h-1)^(2:ℕ))*z 6*z 6))))) +
      (((((-22*h^(2:ℕ)-56*h*s-12*h-22*s+34)/((h-1)^(2:ℕ))*z 6*z 10 +
      (-22*h^(2:ℕ)-8*h*s+36*h+14*s-14)/((h-1)^(2:ℕ))*z 6*z 14) +
      ((74*h^(2:ℕ)+56*h*s-92*h-2*s+18)/((h-1)^(2:ℕ))*z 6*z 15 +
      ((23*h^(3:ℕ)+16*h^(2:ℕ)*s-30*h^(2:ℕ)-2*h*s+7*h)/((h-1)^(2:ℕ))*z 6*z 16 +
      (-24*h^(2:ℕ)-24*h*s+24*h-4*s)/((h-1)^(3:ℕ))*z 7*z 7))) +
      (((-36*h^(2:ℕ)-44*h*s+28*h-8*s+8)/((h-1)^(3:ℕ))*z 7*z 11 +
      ((36*h^(2:ℕ)+4*h*s-68*h+32)/((h-1)^(3:ℕ))*z 7*z 12 +
      (-16*h-16*s+16)/((h-1)^(2:ℕ))*z 8*z 8)) +
      ((-52*h-52*s+52)/((h-1)^(2:ℕ))*z 8*z 9 +
      ((16*h^(2:ℕ)+16*h*s-16*h)/((h-1)^(2:ℕ))*z 8*z 13 +
      (80*h+80*s-80)/((h-1)^(2:ℕ))*z 9*z 9)))) +
      ((((22*h^(2:ℕ)+22*h*s-22*h)/((h-1)^(2:ℕ))*z 9*z 13 +
      ((-48*h^(2:ℕ)-56*h*s+40*h-8*s+8)/((h-1)^(2:ℕ))*z 10*z 10 +
      (-12*h^(2:ℕ)+24*h+8*s-12)/((h-1)^(2:ℕ))*z 10*z 14)) +
      ((76*h^(2:ℕ)+64*h*s-88*h-4*s+12)/((h-1)^(2:ℕ))*z 10*z 15 +
      ((22*h^(3:ℕ)+16*h^(2:ℕ)*s-28*h^(2:ℕ)-2*h*s+6*h)/((h-1)^(2:ℕ))*z 10*z 16 +
      (-16*h^(2:ℕ)-20*h*s+12*h-4*s+4)/((h-1)^(3:ℕ))*z 11*z 11))) +
      (((12*h^(2:ℕ)+4*h*s-20*h+8)/((h-1)^(3:ℕ))*z 11*z 12 +
      ((-8)/(h-1)*z 12*z 12 +
      (-4*h^(3:ℕ)-4*h^(2:ℕ)*s+4*h^(2:ℕ))/((h-1)^(2:ℕ))*z 13*z 13)) +
      ((8*h^(2:ℕ)+8*h*s-8*h-4*s)/((h-1)^(2:ℕ))*z 14*z 14 +
      ((-8*h^(2:ℕ)-8*h*s+8*h+4*s)/((h-1)^(2:ℕ))*z 14*z 15 +
      (-4*h^(3:ℕ)-4*h^(2:ℕ)*s+4*h^(2:ℕ)+2*h*s)/((h-1)^(2:ℕ))*z 14*z 16))))))

theorem corrected178 (z : V) :
    quad 0 z (Ends.corrected s u 0 178) = block178 h s z := by
  have row178 : quad 0 z (Minus.source s u 178) = Dv0_33 h s z := readDv0_33 spec e z
  have row40 : quad 0 z (Minus.source s u 40) = H33 h s z := readH33 spec e z
  have row55 : quad 0 z (Minus.source s u 55) = M55 h s z := readM55 spec e z
  rw [Ends.corrected,Ends.adjust_map]
  simp only [Ends.adjust,Nat.reduceMod,Function.comp_apply,smul_eq_mul,
    row178, row40, row55]
  simp [block178,Dv0_33,H33,M55]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

open Radix
omit spec e in
theorem comparison178 {s u : ℝ} (spec : Angle.Simple s u) : Ends.Entry s u 33 := by
  intro z
  change Ends.co (Gap.polynomial [[0],[0,2]]) (Ends.height s u) u *
    quad 0 (Ends.plane (Ends.half s u) z) (Ends.corrected s u 0 178) =
    (2*(gap (s : ℂ) u)*((ratio (s : ℂ) u)+1)) * Ends.value (Ends.height s u) u z Ends.q178
  rw [corrected178 spec rfl]
  simp [Ends.co,Ends.value,Ends.q178,Gap.polynomial,Gap.horner,Gap.integer,Form.read,
    Ends.height_cast,Ends.plane,Ends.half,block178]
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
