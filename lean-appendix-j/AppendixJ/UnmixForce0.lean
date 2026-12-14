import AppendixJ.UnmixBrackets0
import AppendixJ.UnmixBrackets1
import AppendixJ.UnmixBrackets2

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

def R0 (h s : ℂ) (z : V) : ℂ :=
      ((((-3*z 0*z 0 +
      4*z 0*z 8) +
      (-5*z 0*z 9 +
      (-2*h*z 0*z 13 +
      (2-2*h)/(s)*z 1*z 5))) +
      (((h^(2:ℕ)-2*h+8*s+1)/(4*h*s)*z 2*z 2 +
      ((h-1)/(2*s)*z 2*z 4 +
      -4*z 2*z 6)) +
      (-4*z 2*z 10 +
      ((h-1)/(h+s-1)*z 3*z 3 +
      (-2*h*s-2*h+2)/((h-1)*(h+s-1))*z 3*z 7)))) +
      ((((-h^(2:ℕ)-2*h*s+1)/((h-1)*(h+s-1))*z 3*z 11 +
      ((h^(2:ℕ)+h*s-h-s)/(4*s*(h+s-1))*z 4*z 4 +
      (3*h-3)/(2*(h+s-1))*z 4*z 6)) +
      ((h-1)/(h+s-1)*z 4*z 10 +
      ((h-1)/(s)*z 5*z 5 +
      (-h^(2:ℕ)+4*h*s+6*h-5)/(4*(h+s-1))*z 6*z 6))) +
      (((-h^(2:ℕ)+2*h-1)/(h+s-1)*z 6*z 10 +
      ((1-h)/(h+s-1)*z 7*z 11 +
      (1-h)/(h+s-1)*z 7*z 12)) +
      (2*z 8*z 8 +
      (z 8*z 9 +
      (-h)/(2)*z 8*z 13)))))

theorem readR0 (z : V) :
    quad 0 z (forceAt (metric s u) bx qx 0) =
      R0 h s z := by
  dsimp [forceAt,pairAt,left,right,labelIndex,finProdFinEquiv,labelPart,transport,labelCoeff]
  simp only [diff_add,diff_smul,diff_pair,Fin.sum_univ_three]
  simp [quad_mul,quad_b,var_mul,base_b,var_b,bracket_lin spec,bracket_base,
    bracketBase,bracketLin,cylinderPoint,cylinderPolynomials,
    show ∀ x y : Fin 9 → P, Jet.diff x y 0 = 0 from by simp [Jet.diff],
    readY0_0 spec e,readY0_2 spec e,readY0_3 spec e,readY0_4 spec e,readY0_6 spec e,readY0_7 spec e,readY1_0 spec e,readY1_1 (h := h),readY1_3 spec e,readY1_5 spec e,readY1_6 spec e,readY1_8 spec e,readY2_0 (h := h)]
  simp [Y0_0,Y0_2,Y0_3,Y0_4,Y0_6,Y0_7,Y1_0,Y1_1,Y1_3,Y1_5,Y1_6,Y1_8,Y2_0,R0,smul_eq_mul,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
