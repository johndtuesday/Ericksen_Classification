import AppendixJ.EndptEntry
import AppendixJ.UnmixSpatial0_37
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

def block190 (h s : ℂ) (z : V) : ℂ :=
      ((((((48*h+48*s-48)/((h-1)^(2:ℕ))*z 0*z 0 +
      (-32*h-32*s+32)/((h-1)^(2:ℕ))*z 0*z 8) +
      ((96*h+96*s-96)/((h-1)^(2:ℕ))*z 0*z 9 +
      ((-28*h^(2:ℕ)-28*h*s+28*h)/((h-1)^(2:ℕ))*z 0*z 13 +
      (12*h+12*s-12)/(s*(h-1))*z 1*z 5))) +
      (((36*h+36*s-36)/(h*(h-1)^(2:ℕ))*z 2*z 2 +
      ((-72*h-72*s+72)/((h-1)^(2:ℕ))*z 2*z 6 +
      (-118*h-118*s+118)/((h-1)^(2:ℕ))*z 2*z 10)) +
      ((46*h+46*s-46)/((h-1)^(2:ℕ))*z 2*z 14 +
      ((46*h+46*s-46)/((h-1)^(2:ℕ))*z 2*z 15 +
      (6*h^(2:ℕ)+4*h*s-8*h-2*s+2)/((h-1)^(2:ℕ))*z 2*z 16)))) +
      ((((132)/(h-1)*z 3*z 3 +
      ((-12*h^(2:ℕ)+12*h*s+36*h-24)/((h-1)^(3:ℕ))*z 3*z 7 +
      (204*h^(2:ℕ)+12*h*s-396*h+192)/((h-1)^(3:ℕ))*z 3*z 11)) +
      ((64)/(h-1)*z 3*z 12 +
      ((-120)/((h-1)^(2:ℕ))*z 4*z 4 +
      (524)/(h-1)*z 4*z 6))) +
      (((232*h-6*s-238)/((h-1)^(2:ℕ))*z 4*z 10 +
      ((-20*h+6*s+26)/((h-1)^(2:ℕ))*z 4*z 14 +
      (52*h+6*s-46)/((h-1)^(2:ℕ))*z 4*z 15)) +
      ((49*h)/(h-1)*z 4*z 16 +
      ((12*h+12*s-12)/(s*(h-1))*z 5*z 5 +
      (-464*h^(2:ℕ)+48*h*s+976*h-12*s-512)/((h-1)^(2:ℕ))*z 6*z 6))))) +
      (((((-330*h^(2:ℕ)+100*h*s+760*h-30*s-430)/((h-1)^(2:ℕ))*z 6*z 10 +
      (14*h^(2:ℕ)-16*h*s-44*h+18*s+30)/((h-1)^(2:ℕ))*z 6*z 14) +
      ((-74*h^(2:ℕ)-4*h*s+144*h+6*s-70)/((h-1)^(2:ℕ))*z 6*z 15 +
      ((-51*h^(3:ℕ)-4*h^(2:ℕ)*s+98*h^(2:ℕ)+2*h*s-47*h)/((h-1)^(2:ℕ))*z 6*z 16 +
      (72*h^(2:ℕ)+72*h*s-72*h+12*s)/((h-1)^(3:ℕ))*z 7*z 7))) +
      (((60*h^(2:ℕ)+132*h*s+12*h+24*s-72)/((h-1)^(3:ℕ))*z 7*z 11 +
      ((-52)/(h-1)*z 7*z 12 +
      (72*h+72*s-72)/((h-1)^(2:ℕ))*z 8*z 8)) +
      ((-84*h-84*s+84)/((h-1)^(2:ℕ))*z 8*z 9 +
      ((-28*h^(2:ℕ)-34*h*s+22*h-6*s+6)/((h-1)^(2:ℕ))*z 8*z 13 +
      (48*h+48*s-48)/((h-1)^(2:ℕ))*z 9*z 9)))) +
      ((((-2*h^(2:ℕ)-2*h*s+2*h)/((h-1)^(2:ℕ))*z 9*z 13 +
      ((-56*h^(2:ℕ)+28*h*s+140*h-12*s-84)/((h-1)^(2:ℕ))*z 10*z 10 +
      (-12*h^(2:ℕ)-12*h*s+12*h+20*s)/((h-1)^(2:ℕ))*z 10*z 14)) +
      ((-36*h^(2:ℕ)-12*h*s+60*h-24)/((h-1)^(2:ℕ))*z 10*z 15 +
      ((-34*h^(3:ℕ)-6*h^(2:ℕ)*s+62*h^(2:ℕ)-28*h)/((h-1)^(2:ℕ))*z 10*z 16 +
      (120*h^(2:ℕ)+60*h*s-180*h+12*s+60)/((h-1)^(3:ℕ))*z 11*z 11))) +
      (((60)/(h-1)*z 11*z 12 +
      ((16)/(h-1)*z 12*z 12 +
      (20*h^(3:ℕ)-h^(2:ℕ)*s-41*h^(2:ℕ)+3*h*s+21*h)/((h-1)^(2:ℕ))*z 13*z 13)) +
      ((8*h^(2:ℕ)-16*h-4*s+8)/((h-1)^(2:ℕ))*z 14*z 14 +
      ((-8*h^(2:ℕ)+16*h+4*s-8)/((h-1)^(2:ℕ))*z 14*z 15 +
      (-4*h^(3:ℕ)+8*h^(2:ℕ)+2*h*s-4*h)/((h-1)^(2:ℕ))*z 14*z 16))))))

theorem corrected190 (z : V) :
    quad 0 z (Ends.corrected s u 0 190) = block190 h s z := by
  have row190 : quad 0 z (Minus.source s u 190) = Dv0_37 h s z := readDv0_37 spec e z
  have row40 : quad 0 z (Minus.source s u 40) = H33 h s z := readH33 spec e z
  have row55 : quad 0 z (Minus.source s u 55) = M55 h s z := readM55 spec e z
  rw [Ends.corrected,Ends.adjust_map]
  simp only [Ends.adjust,Nat.reduceMod,Function.comp_apply,smul_eq_mul,
    row190, row40, row55]
  simp [block190,Dv0_37,H33,M55]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

open Radix
omit spec e in
theorem comparison190 {s u : ℝ} (spec : Angle.Simple s u) : Ends.Entry s u 36 := by
  intro z
  change Ends.co (Gap.polynomial [[-2,2]]) (Ends.height s u) u *
    quad 0 (Ends.plane (Ends.half s u) z) (Ends.corrected s u 0 190) =
    (2*(gap (s : ℂ) u)) * Ends.value (Ends.height s u) u z Ends.q190
  rw [corrected190 spec rfl]
  simp [Ends.co,Ends.value,Ends.q190,Gap.polynomial,Gap.horner,Gap.integer,Form.read,
    Ends.height_cast,Ends.plane,Ends.half,block190]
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
