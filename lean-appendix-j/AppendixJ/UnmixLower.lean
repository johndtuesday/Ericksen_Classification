import AppendixJ.UnmixForce6
import AppendixJ.UnmixForce2
import AppendixJ.UnmixForce4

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

def A0 (h _s : ℂ) (z : V) : ℂ :=
      (((-8*z 0*z 6 +
      -4*z 0*z 10) +
      ((-8)/(h-1)*z 1*z 7 +
      (-4)/(h-1)*z 1*z 11)) +
      (((4)/(h-1)*z 4*z 9 +
      (4)/(h-1)*z 5*z 7) +
      (4*z 6*z 8 +
      (-4*z 6*z 9 +
      -2*h*z 6*z 13))))

theorem readA0 (z : V) :
    quad 0 z (source s u 0) =
      A0 h s z := by
  change quad 0 z (lower (labelRatio (metric s u)) (forceAt (metric s u) bx qx) tx 0) = _
  simp [lower,lowerIndex,curlRows,pairAt,symbolCurl,left,right,labelIndex,finProdFinEquiv,
    labelSymbol,restore,smul_eq_mul,readR6 spec e,readR2 spec e,readR4 spec e,R6,R2,R4,A0]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
