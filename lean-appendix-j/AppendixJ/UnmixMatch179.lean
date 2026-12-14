import AppendixJ.EndptEntry
import AppendixJ.UnmixSpatial1_33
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

def block179 (h s : ℂ) (z : V) : ℂ :=
      (((((-16*h-16*s+16)/(s*(h-1))*z 0*z 5 +
      ((112*h+112*s-112)/((h-1)^(3:ℕ))*z 2*z 7 +
      (112*h+112*s-112)/((h-1)^(3:ℕ))*z 2*z 11)) +
      (((-32*h-32*s+32)/(s*(h-1))*z 2*z 12 +
      (52)/(h-1)*z 3*z 6) +
      ((80*h^(2:ℕ)-4*h*s-164*h+84)/((h-1)^(3:ℕ))*z 3*z 10 +
      (-20*h^(2:ℕ)+4*h*s+44*h-24)/((h-1)^(3:ℕ))*z 3*z 14))) +
      ((((52*h^(2:ℕ)+4*h*s-100*h+48)/((h-1)^(3:ℕ))*z 3*z 15 +
      (10*h)/(h-1)*z 3*z 16) +
      ((24*h+8*s-16)/((h-1)^(3:ℕ))*z 4*z 7 +
      (24*h+8*s-16)/((h-1)^(3:ℕ))*z 4*z 11)) +
      (((-8*h-4*s+4)/(s*(h-1))*z 4*z 12 +
      (-40*h-40*s+40)/(s*(h-1))*z 5*z 8) +
      ((-8*h-8*s+8)/(s*(h-1))*z 5*z 9 +
      (8*h^(2:ℕ)+10*h*s-6*h-2*s-2)/(s*(h-1))*z 5*z 13)))) +
      ((((-128*h^(2:ℕ)-56*h*s+200*h+8*s-72)/((h-1)^(3:ℕ))*z 6*z 7 +
      ((-100*h^(2:ℕ)-56*h*s+144*h+8*s-44)/((h-1)^(3:ℕ))*z 6*z 11 +
      (16*h^(2:ℕ)+8*h*s-24*h+20*s+8)/(s*(h-1))*z 6*z 12)) +
      (((-152*h^(2:ℕ)-120*h*s+184*h-12*s-32)/((h-1)^(3:ℕ))*z 7*z 10 +
      (104*h^(2:ℕ)+84*h*s-124*h+8*s+20)/((h-1)^(3:ℕ))*z 7*z 14) +
      ((48*h^(2:ℕ)+72*h*s-24*h+12*s-24)/((h-1)^(3:ℕ))*z 7*z 15 +
      (-8*h)/(h-1)*z 7*z 16))) +
      ((((-76*h^(2:ℕ)-116*h*s+36*h-12*s+40)/((h-1)^(3:ℕ))*z 10*z 11 +
      (16*h^(2:ℕ)+8*h*s-24*h+28*s+8)/(s*(h-1))*z 10*z 12) +
      ((48*h^(2:ℕ)+80*h*s-16*h+8*s-32)/((h-1)^(3:ℕ))*z 11*z 14 +
      (80*h^(2:ℕ)+68*h*s-92*h+12*s+12)/((h-1)^(3:ℕ))*z 11*z 15)) +
      (((8*h)/(h-1)*z 11*z 16 +
      (-64)/(h-1)*z 12*z 14) +
      ((24)/(h-1)*z 12*z 15 +
      (24*h)/(h-1)*z 12*z 16)))))

theorem corrected179 (z : V) :
    quad 0 z (Ends.corrected s u 0 179) = block179 h s z := by
  have row179 : quad 0 z (Minus.source s u 179) = Dv1_33 h s z := readDv1_33 spec e z
  have row40 : quad 0 z (Minus.source s u 40) = H33 h s z := readH33 spec e z
  have row55 : quad 0 z (Minus.source s u 55) = M55 h s z := readM55 spec e z
  rw [Ends.corrected,Ends.adjust_map]
  simp only [Ends.adjust,Nat.reduceMod,Function.comp_apply,smul_eq_mul,
    row179, row40, row55]
  simp [block179,Dv1_33,H33,M55]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

open Radix
omit spec e in
theorem comparison179 {s u : ℝ} (spec : Angle.Simple s u) : Ends.Entry s u 34 := by
  intro z
  change Ends.co (Gap.polynomial [[0],[0,1]]) (Ends.height s u) u *
    quad 0 (Ends.plane (Ends.half s u) z) (Ends.corrected s u 0 179) =
    (2*(gap (s : ℂ) u)*((ratio (s : ℂ) u)+1)) * Ends.value (Ends.height s u) u z Ends.q179
  rw [corrected179 spec rfl]
  simp [Ends.co,Ends.value,Ends.q179,Gap.polynomial,Gap.horner,Gap.integer,Form.read,
    Ends.height_cast,Ends.plane,Ends.half,block179]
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
