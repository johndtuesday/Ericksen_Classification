import AppendixJ.EndptEntry
import AppendixJ.UnmixSpatial1_44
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

def block212 (h s : ℂ) (z : V) : ℂ :=
      (((((-8*h-8*s+8)/(s*(h-1))*z 0*z 5 +
      ((8*h^(2:ℕ)+8*h*s-8*h+4*s)/(h*s*(h-1))*z 2*z 12 +
      (-36)/(h-1)*z 3*z 6)) +
      ((-68*h^(2:ℕ)+4*h*s+140*h+8*s-72)/((h-1)^(3:ℕ))*z 3*z 10 +
      ((24*h^(2:ℕ)-4*h*s-52*h-8*s+28)/((h-1)^(3:ℕ))*z 3*z 14 +
      (-48*h^(2:ℕ)-4*h*s+92*h-8*s-44)/((h-1)^(3:ℕ))*z 3*z 15))) +
      (((-10*h)/(h-1)*z 3*z 16 +
      ((-16*h^(2:ℕ)-8*h*s+24*h+16*s-8)/((h-1)^(4:ℕ))*z 4*z 7 +
      (-16*h^(2:ℕ)-8*h*s+24*h+16*s-8)/((h-1)^(4:ℕ))*z 4*z 11)) +
      (((4*h^(2:ℕ)+4*h*s-4*h-8*s)/(s*(h-1)^(2:ℕ))*z 4*z 12 +
      (-16*h-16*s+16)/(s*(h-1))*z 5*z 8) +
      ((10*h^(2:ℕ)+10*h*s-10*h+2*s)/(s*(h-1))*z 5*z 13 +
      (56*h^(2:ℕ)-112*h-64*s+56)/((h-1)^(3:ℕ))*z 6*z 7)))) +
      ((((44*h^(2:ℕ)-88*h-64*s+44)/((h-1)^(3:ℕ))*z 6*z 11 +
      ((-8*h^(2:ℕ)+16*h+12*s-8)/(s*(h-1))*z 6*z 12 +
      (40*h^(2:ℕ)+8*h*s-72*h+8*s+32)/((h-1)^(3:ℕ))*z 7*z 10)) +
      (((-28*h^(2:ℕ)-28*h*s+28*h-36*s)/((h-1)^(3:ℕ))*z 7*z 14 +
      (-16*h*s-16*h-40*s+16)/((h-1)^(3:ℕ))*z 7*z 15) +
      ((16*h*s)/((h-1)^(3:ℕ))*z 7*z 16 +
      (-24*h^(2:ℕ)+4*h*s+52*h+16*s-28)/((h-1)^(3:ℕ))*z 10*z 11))) +
      (((-8*h^(4:ℕ)+32*h^(3:ℕ)+4*h^(2:ℕ)*s-48*h^(2:ℕ)-8*h*s+32*h-8*s^(2:ℕ)+4*s-8)/(s*(h-1)^(3:ℕ))*z 10*z 12 +
      ((-24*h*s-24*h-44*s+24)/((h-1)^(3:ℕ))*z 11*z 14 +
      (-28*h^(2:ℕ)-12*h*s+44*h-48*s-16)/((h-1)^(3:ℕ))*z 11*z 15)) +
      (((-8*h^(3:ℕ)+16*h^(2:ℕ)+16*h*s-8*h)/((h-1)^(3:ℕ))*z 11*z 16 +
      (8*h^(2:ℕ)-16*h+8*s+8)/((h-1)^(3:ℕ))*z 12*z 14) +
      ((-32*h^(2:ℕ)+64*h+8*s-32)/((h-1)^(3:ℕ))*z 12*z 15 +
      (-24*h)/(h-1)*z 12*z 16)))))

theorem corrected212 (z : V) :
    quad 0 z (Ends.corrected s u 0 212) = block212 h s z := by
  have row212 : quad 0 z (Minus.source s u 212) = Dv1_44 h s z := readDv1_44 spec e z
  have row40 : quad 0 z (Minus.source s u 40) = H33 h s z := readH33 spec e z
  have row55 : quad 0 z (Minus.source s u 55) = M55 h s z := readM55 spec e z
  rw [Ends.corrected,Ends.adjust_map]
  simp only [Ends.adjust,Nat.reduceMod,Function.comp_apply,smul_eq_mul,
    row212, row40, row55]
  simp [block212,Dv1_44,H33,M55]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

open Radix
omit spec e in
theorem comparison212 {s u : ℝ} (spec : Angle.Simple s u) : Ends.Entry s u 39 := by
  intro z
  change Ends.co (Gap.polynomial [[1,-1],[0,1]]) (Ends.height s u) u *
    quad 0 (Ends.plane (Ends.half s u) z) (Ends.corrected s u 0 212) =
    (2*(gap (s : ℂ) u)*(ratio (s : ℂ) u)) * Ends.value (Ends.height s u) u z Ends.q212
  rw [corrected212 spec rfl]
  simp [Ends.co,Ends.value,Ends.q212,Gap.polynomial,Gap.horner,Gap.integer,Form.read,
    Ends.height_cast,Ends.plane,Ends.half,block212]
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
