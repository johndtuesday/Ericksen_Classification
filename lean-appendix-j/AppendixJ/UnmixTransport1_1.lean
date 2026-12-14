import AppendixJ.UnmixDomain
import AppendixJ.NormalForcing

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

def Cq1_1 (h _s : ℂ) (z : V) : ℂ :=
      ((2*z 3*z 10 +
      (-z 3*z 14 +
      z 3*z 15)) +
      (((h)/(2)*z 3*z 16 +
      (-2)/(h-1)*z 4*z 7) +
      ((-2)/(h-1)*z 4*z 11 +
      -z 5*z 13)))

theorem readCq1_1 (z : V) :
    quad 0 z (transport bx (second (metric s u) bx qx tx) 1 1) =
      Cq1_1 h s z := by
  have f := Normal.forcing spec 0
  simp [transport,Fin.sum_univ_three,left,right,labelCoeff,quad_mul,quad_b,
    gradient_lin spec z f,gradientLin,var_b,base_b,cylinderPoint,cylinderPolynomials,
    Cq1_1]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
