import AppendixJ.EndptEntry
import AppendixJ.UnmixSpatial1_11
import AppendixJ.UnmixCondition0
import AppendixJ.UnmixSpatial0_0
import AppendixJ.UnmixLower
import AppendixJ.UnmixCondition11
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

def block113 (h s : ℂ) (z : V) : ℂ :=
      (((((32)/((h-1)^(2:ℕ))*z 0*z 4 +
      ((-128)/(h-1)*z 0*z 6 +
      (36)/(h-1)*z 0*z 10)) +
      (((-20)/(h-1)*z 0*z 14 +
      (60)/(h-1)*z 0*z 15) +
      ((4*h)/(h-1)*z 0*z 16 +
      (-40)/((h-1)^(2:ℕ))*z 1*z 7))) +
      (((-40)/((h-1)^(2:ℕ))*z 1*z 11 +
      ((-8)/(s)*z 3*z 5 +
      (4*h^(2:ℕ)-8*h-12*s+4)/(s*(h-1)^(2:ℕ))*z 4*z 8)) +
      (((32)/((h-1)^(2:ℕ))*z 4*z 9 +
      (-2*h^(3:ℕ)+4*h^(2:ℕ)+6*h*s-2*h)/(s*(h-1)^(2:ℕ))*z 4*z 13) +
      ((24*h^(2:ℕ)-48*h+24*s+24)/(s*(h-1)^(2:ℕ))*z 5*z 7 +
      (24)/((h-1)^(2:ℕ))*z 5*z 11)))) +
      ((((32)/(s)*z 5*z 12 +
      ((-16*h^(2:ℕ)-16*h*s+16*h+64*s)/(s*(h-1))*z 6*z 8 +
      (-128)/(h-1)*z 6*z 9)) +
      (((8*h^(3:ℕ)+8*h^(2:ℕ)*s-8*h^(2:ℕ)-36*h*s)/(s*(h-1))*z 6*z 13 +
      (-16*h^(2:ℕ)-16*h*s+16*h+12*s)/(s*(h-1))*z 8*z 10) +
      ((36)/(h-1)*z 8*z 14 +
      (-28)/(h-1)*z 8*z 15))) +
      ((((-20*h)/(h-1)*z 8*z 16 +
      (64)/(h-1)*z 9*z 10) +
      ((-48)/(h-1)*z 9*z 14 +
      (32)/(h-1)*z 9*z 15)) +
      (((4*h)/(h-1)*z 9*z 16 +
      (8*h^(3:ℕ)+8*h^(2:ℕ)*s-8*h^(2:ℕ)-20*h*s)/(s*(h-1))*z 10*z 13) +
      ((-8*h)/(h-1)*z 13*z 14 +
      (2*h^(2:ℕ))/(h-1)*z 13*z 16)))))

theorem corrected113 (z : V) :
    quad 0 z (Ends.corrected s u 0 113) = block113 h s z := by
  have row113 : quad 0 z (Minus.source s u 113) = Dv1_11 h s z := readDv1_11 spec e z
  have row7 : quad 0 z (Minus.source s u 7) = H0 h s z := readH0 spec e z
  have row79 : quad 0 z (Minus.source s u 79) = Dv0_0 h s z := readDv0_0 spec e z
  have row0 : quad 0 z (Minus.source s u 0) = A0 h s z := readA0 spec e z
  have row18 : quad 0 z (Minus.source s u 18) = H11 h s z := readH11 spec e z
  have row52 : quad 0 z (Minus.source s u 52) = M52 h s z := readM52 spec e z
  rw [Ends.corrected,Ends.adjust_map]
  simp only [Ends.adjust,Nat.reduceMod,Function.comp_apply,smul_eq_mul,
    row113, row7, row79, row0, row18, row52]
  simp [block113,Dv1_11,H0,Dv0_0,A0,H11,M52]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

open Radix
omit spec e in
theorem comparison113 {s u : ℝ} (spec : Angle.Simple s u) : Ends.Entry s u 24 := by
  intro z
  change Ends.co (Gap.polynomial [[1,-2,1]]) (Ends.height s u) u *
    quad 0 (Ends.plane (Ends.half s u) z) (Ends.corrected s u 0 113) =
    (1) * Ends.value (Ends.height s u) u z Ends.q113
  rw [corrected113 spec rfl]
  simp [Ends.co,Ends.value,Ends.q113,Gap.polynomial,Gap.horner,Gap.integer,Form.read,
    Ends.height_cast,Ends.plane,Ends.half,block113]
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
