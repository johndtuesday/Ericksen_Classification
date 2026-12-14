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

def R6 (h _s : ℂ) (z : V) : ℂ :=
      (((-8*z 0*z 6 +
      (-4*z 0*z 10 +
      (-4)/(h-1)*z 1*z 3)) +
      (((-8)/(h-1)*z 1*z 7 +
      (-8)/(h-1)*z 1*z 11) +
      (-z 2*z 13 +
      (2)/(h-1)*z 3*z 5))) +
      (((2)/(h-1)*z 4*z 9 +
      ((h)/(h-1)*z 4*z 13 +
      (4)/(h-1)*z 5*z 7)) +
      (((-2)/(h-1)*z 5*z 11 +
      4*z 6*z 8) +
      (-4*z 6*z 9 +
      -2*h*z 6*z 13))))

theorem readR6 (z : V) :
    quad 0 z (forceAt (metric s u) bx qx 6) =
      R6 h s z := by
  dsimp [forceAt,pairAt,left,right,labelIndex,finProdFinEquiv,labelPart,transport,labelCoeff]
  simp only [diff_add,diff_smul,diff_pair,Fin.sum_univ_three]
  simp [quad_mul,quad_b,var_mul,base_b,var_b,bracket_lin spec,bracket_base,
    bracketBase,bracketLin,cylinderPoint,cylinderPolynomials,
    show ∀ x y : Fin 9 → P, Jet.diff x y 0 = 0 from by simp [Jet.diff],
    readY0_0 spec e,readY0_1 spec e,readY0_4 spec e,readY0_5 spec e,readY0_6 spec e,readY0_7 spec e,readY1_1 (h := h),readY1_5 spec e,readY1_6 spec e,readY2_6 (h := h)]
  simp [Y0_0,Y0_1,Y0_4,Y0_5,Y0_6,Y0_7,Y1_1,Y1_5,Y1_6,Y2_6,R6,smul_eq_mul,show metric s u 0 = s from rfl,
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
