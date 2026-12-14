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

def R7 (h s : ℂ) (z : V) : ℂ :=
      (((2*z 0*z 3 +
      (2*z 0*z 11 +
      -2*z 1*z 6)) +
      (2*z 1*z 10 +
      (-z 1*z 14 +
      (h+s-1)/(s)*z 2*z 5))) +
      ((-z 3*z 8 +
      (z 3*z 9 +
      (h-1)/(s)*z 4*z 5)) +
      ((z 5*z 10 +
      -z 5*z 14) +
      (-z 7*z 9 +
      -2*z 8*z 11))))

theorem readR7 (z : V) :
    quad 0 z (forceAt (metric s u) bx qx 7) =
      R7 h s z := by
  dsimp [forceAt,pairAt,left,right,labelIndex,finProdFinEquiv,labelPart,transport,labelCoeff]
  simp only [diff_add,diff_smul,diff_pair,Fin.sum_univ_three]
  simp [quad_mul,quad_b,var_mul,base_b,var_b,bracket_lin spec,bracket_base,
    bracketBase,bracketLin,cylinderPoint,cylinderPolynomials,
    show ∀ x y : Fin 9 → P, Jet.diff x y 0 = 0 from by simp [Jet.diff],
    readY0_0 spec e,readY0_1 spec e,readY0_6 spec e,readY0_7 spec e,readY0_8 spec e,readY1_0 spec e,readY1_1 (h := h),readY1_3 spec e,readY1_4 spec e,readY1_5 spec e,readY1_7 spec e,readY1_8 spec e,readY2_7 spec e]
  simp [Y0_0,Y0_1,Y0_6,Y0_7,Y0_8,Y1_0,Y1_1,Y1_3,Y1_4,Y1_5,Y1_7,Y1_8,Y2_7,R7,smul_eq_mul,show metric s u 0 = s from rfl,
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
