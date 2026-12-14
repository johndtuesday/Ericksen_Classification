import AppendixJ.UnmixDomain
import AppendixJ.NormalForcing
import AppendixJ.UnmixRestore0
import AppendixJ.UnmixRestore1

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

def Cq0_5 (h s : ℂ) (z : V) : ℂ :=
      ((((h)/(2)*z 0*z 16 +
      (2-2*h)/(s)*z 1*z 12) +
      ((h+s-1)/(s)*z 2*z 8 +
      (-h*s-h-s+1)/(2*s)*z 2*z 13)) +
      (((h^(2:ℕ)-h)/(2*s)*z 4*z 13 +
      (1-h)/(s)*z 5*z 7) +
      ((1-h)/(s)*z 5*z 11 +
      (2*h*z 6*z 13 +
      3*z 8*z 14))))

theorem readCq0_5 (z : V) :
    quad 0 z (transport bx (second (metric s u) bx qx tx) 0 5) =
      Cq0_5 h s z := by
  have f := Normal.forcing spec 0
  simp [transport,Fin.sum_univ_three,left,right,labelCoeff,quad_mul,quad_b,
    gradient_lin spec z f,gradientLin,var_b,base_b,cylinderPoint,cylinderPolynomials,
    Cq0_5,readE0_5 spec e,readE1_5 spec e,E0_5,E1_5]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
