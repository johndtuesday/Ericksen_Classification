import AppendixJ.EndptEntry
import AppendixJ.UnmixDefect56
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

def block56 (h s : ℂ) (z : V) : ℂ :=
      ((((((-8*h-8*s+8)/(s*(h-1))*z 0*z 8 +
      (4*h^(2:ℕ)+4*h*s-4*h-12*s)/(s*(h-1))*z 0*z 13) +
      ((2*h+2*s-2)/(s*(h-1))*z 2*z 10 +
      (-10*h^(2:ℕ)-10*h*s+10*h+12*s)/(h*s*(h-1))*z 2*z 14)) +
      (((-2*h-2*s+2)/(s*(h-1))*z 2*z 15 +
      (h^(2:ℕ)+2*h*s-1)/(s*(h-1))*z 2*z 16) +
      ((-4)/(s)*z 3*z 3 +
      ((-4*s-4)/(s*(h-1))*z 3*z 7 +
      (-8*h-4*s+4)/(s*(h-1))*z 3*z 11)))) +
      ((((4)/(s*(h-1))*z 4*z 4 +
      (-12)/(s)*z 4*z 6) +
      ((-2*h+2*s+4)/(s*(h-1))*z 4*z 10 +
      (-2*h-2*s)/(s*(h-1))*z 4*z 14)) +
      (((-2*h-2*s)/(s*(h-1))*z 4*z 15 +
      (-3*h^(3:ℕ)+6*h^(2:ℕ)-2*h*s-3*h)/(s*(h-1)^(2:ℕ))*z 4*z 16) +
      ((8*h^(2:ℕ)-16*h+16*s+8)/(s*(h-1))*z 6*z 6 +
      ((-4*h*s-4*h+54*s+4)/(s*(h-1))*z 6*z 10 +
      (-42)/(h-1)*z 6*z 14))))) +
      (((((-2)/(h-1)*z 6*z 15 +
      (4*h)/(h-1)*z 6*z 16) +
      ((-8*h^(2:ℕ)-8*h*s+8*h-40*s)/(s*(h-1)^(2:ℕ))*z 7*z 7 +
      (-8*h^(2:ℕ)-12*h*s+4*h-76*s+4)/(s*(h-1)^(2:ℕ))*z 7*z 11)) +
      (((16*h^(2:ℕ)+4*h*s-28*h+4*s+12)/(s*(h-1)^(2:ℕ))*z 7*z 12 +
      (-12*h-12*s+12)/(s*(h-1))*z 8*z 9) +
      ((4*h^(2:ℕ)+4*h*s-4*h+6*s)/(s*(h-1))*z 8*z 13 +
      ((6*h^(2:ℕ)+6*h*s-6*h-12*s)/(s*(h-1))*z 9*z 13 +
      (24)/(h-1)*z 10*z 10)))) +
      ((((-32)/(h-1)*z 10*z 14 +
      (36)/(h-1)*z 10*z 15) +
      ((2*h)/(h-1)*z 10*z 16 +
      ((-4*h^(2:ℕ)-4*h*s+4*h-36*s)/(s*(h-1)^(2:ℕ))*z 11*z 11 +
      (16*h^(2:ℕ)+4*h*s-28*h+4*s+12)/(s*(h-1)^(2:ℕ))*z 11*z 12))) +
      (((-8)/(s)*z 12*z 12 +
      (-4*h^(3:ℕ)-2*h^(2:ℕ)*s+6*h^(2:ℕ)+3*h*s-2*h)/(s*(h-1))*z 13*z 13) +
      ((-12)/(h-1)*z 14*z 14 +
      ((-20)/(h-1)*z 14*z 15 +
      (6*h)/(h-1)*z 14*z 16))))))

theorem corrected56 (z : V) :
    quad 0 z (Ends.corrected s u 0 56) = block56 h s z := by
  have row56 : quad 0 z (Minus.source s u 56) = M56 h s z := readM56 spec e z
  have row40 : quad 0 z (Minus.source s u 40) = H33 h s z := readH33 spec e z
  have row55 : quad 0 z (Minus.source s u 55) = M55 h s z := readM55 spec e z
  rw [Ends.corrected,Ends.adjust_map]
  simp only [Ends.adjust,Nat.reduceMod,Function.comp_apply,smul_eq_mul,
    row56, row40, row55]
  simp [block56,M56,H33,M55]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

open Radix
omit spec e in
theorem comparison56 {s u : ℝ} (spec : Angle.Simple s u) : Ends.Entry s u 18 := by
  intro z
  change Ends.co (Gap.polynomial [[0,-2,4,-2],[0,0,-2,2]]) (Ends.height s u) u *
    quad 0 (Ends.plane (Ends.half s u) z) (Ends.corrected s u 0 56) =
    (2*(gap (s : ℂ) u)) * Ends.value (Ends.height s u) u z Ends.q56
  rw [corrected56 spec rfl]
  simp [Ends.co,Ends.value,Ends.q56,Gap.polynomial,Gap.horner,Gap.integer,Form.read,
    Ends.height_cast,Ends.plane,Ends.half,block56]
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
