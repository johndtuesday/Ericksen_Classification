import AppendixJ.EndptEntry
import AppendixJ.UnmixCondition44
import AppendixJ.UnmixCondition33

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

def block51 (h s : ℂ) (z : V) : ℂ :=
      ((((((8*h+8*s-8)/((h-1)^(2:ℕ))*z 0*z 0 +
      (-4*h-4*s+4)/((h-1)^(2:ℕ))*z 0*z 8) +
      ((16*h+16*s-16)/((h-1)^(2:ℕ))*z 0*z 9 +
      (6*h+6*s-6)/(h*(h-1)^(2:ℕ))*z 2*z 2)) +
      (((-12*h-12*s+12)/((h-1)^(2:ℕ))*z 2*z 6 +
      (-20*h-20*s+20)/((h-1)^(2:ℕ))*z 2*z 10) +
      ((4*h^(2:ℕ)+4*h*s-4*h-2*s)/(h*(h-1)^(2:ℕ))*z 2*z 14 +
      ((8*h+8*s-8)/((h-1)^(2:ℕ))*z 2*z 15 +
      (3*h^(2:ℕ)+2*h*s-4*h+s+1)/(2*(h-1)^(2:ℕ))*z 2*z 16)))) +
      ((((4)/(h-1)*z 3*z 3 +
      (2*h^(2:ℕ)-4*h-4*s+2)/((h-1)^(3:ℕ))*z 3*z 7) +
      ((2*h^(2:ℕ)-4*h-4*s+2)/((h-1)^(3:ℕ))*z 3*z 11 +
      (-2)/((h-1)^(2:ℕ))*z 4*z 4)) +
      (((4)/(h-1)*z 4*z 6 +
      (h^(2:ℕ)-2*h-s+1)/((h-1)^(3:ℕ))*z 4*z 10) +
      ((3*h^(2:ℕ)-6*h+s+3)/((h-1)^(3:ℕ))*z 4*z 14 +
      ((-h^(2:ℕ)+2*h+s-1)/((h-1)^(3:ℕ))*z 4*z 15 +
      (4*h+4*s-4)/(s*(h-1))*z 5*z 5))))) +
      (((((8*h^(2:ℕ)+8*h*s-8*h)/((h-1)^(2:ℕ))*z 6*z 6 +
      (19*h^(2:ℕ)+16*h*s-22*h+7*s+3)/((h-1)^(2:ℕ))*z 6*z 10) +
      ((-3*h^(2:ℕ)-2*h*s+4*h-5*s-1)/((h-1)^(2:ℕ))*z 6*z 14 +
      (-h^(2:ℕ)-2*h*s-3*s+1)/((h-1)^(2:ℕ))*z 6*z 15)) +
      (((-h^(3:ℕ)-2*h^(2:ℕ)*s+5*h*s+h)/(2*(h-1)^(2:ℕ))*z 6*z 16 +
      (8*h^(2:ℕ)+8*h*s-8*h-2*s)/((h-1)^(3:ℕ))*z 7*z 7) +
      ((10*h^(2:ℕ)+16*h*s-4*h-8*s-6)/((h-1)^(3:ℕ))*z 7*z 11 +
      ((-12*h^(2:ℕ)+24*h+4*s-12)/((h-1)^(3:ℕ))*z 7*z 12 +
      (16*h+16*s-16)/((h-1)^(2:ℕ))*z 8*z 8)))) +
      ((((-12*h-12*s+12)/((h-1)^(2:ℕ))*z 8*z 9 +
      (-9*h^(2:ℕ)-10*h*s+8*h+1)/((h-1)^(2:ℕ))*z 8*z 13) +
      ((8*h+8*s-8)/((h-1)^(2:ℕ))*z 9*z 9 +
      ((4*h^(2:ℕ)+4*h*s-4*h)/((h-1)^(2:ℕ))*z 9*z 13 +
      (10*h^(2:ℕ)+8*h*s-12*h+4*s+2)/((h-1)^(2:ℕ))*z 10*z 10))) +
      (((-4*h^(2:ℕ)-4*h*s+4*h-4*s)/((h-1)^(2:ℕ))*z 10*z 14 +
      (6*h^(2:ℕ)+8*h*s-4*h-6*s-2)/((h-1)^(3:ℕ))*z 11*z 11) +
      ((-4*h^(2:ℕ)+8*h+4*s-4)/((h-1)^(3:ℕ))*z 11*z 12 +
      ((3*h^(3:ℕ)+2*h^(2:ℕ)*s-4*h^(2:ℕ)+4*h*s+h)/(2*(h-1)^(2:ℕ))*z 13*z 13 +
      (8*s)/((h-1)^(2:ℕ))*z 14*z 14))))))

theorem corrected51 (z : V) :
    quad 0 z (Ends.corrected s u 0 51) = block51 h s z := by
  have row51 : quad 0 z (Minus.source s u 51) = H44 h s z := readH44 spec e z
  have row40 : quad 0 z (Minus.source s u 40) = H33 h s z := readH33 spec e z
  rw [Ends.corrected,Ends.adjust_map]
  simp only [Ends.adjust,Nat.reduceMod,Function.comp_apply,smul_eq_mul,
    row51, row40]
  simp [block51,H44,H33]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

open Radix
omit spec e in
theorem comparison51 {s u : ℝ} (spec : Angle.Simple s u) : Ends.Entry s u 16 := by
  intro z
  change Ends.co (Gap.polynomial [[0,2,-2],[0,0,2]]) (Ends.height s u) u *
    quad 0 (Ends.plane (Ends.half s u) z) (Ends.corrected s u 0 51) =
    ((ratio (s : ℂ) u)*(gap (s : ℂ) u)) * Ends.value (Ends.height s u) u z Ends.q51
  rw [corrected51 spec rfl]
  simp [Ends.co,Ends.value,Ends.q51,Gap.polynomial,Gap.horner,Gap.integer,Form.read,
    Ends.height_cast,Ends.plane,Ends.half,block51]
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
