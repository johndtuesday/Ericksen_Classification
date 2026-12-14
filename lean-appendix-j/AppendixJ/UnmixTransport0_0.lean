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

def Cq0_0 (h s : ℂ) (z : V) : ℂ :=
      ((((-2*z 0*z 0 +
      (4*z 0*z 8 +
      -2*z 0*z 9)) +
      (-h*z 0*z 13 +
      ((3-3*h)/(s)*z 1*z 5 +
      (h^(2:ℕ)-2*h+8*s+1)/(4*h*s)*z 2*z 2))) +
      (((h-1)/(2*s)*z 2*z 4 +
      (-4*z 2*z 6 +
      -4*z 2*z 10)) +
      ((2*z 2*z 14 +
      z 2*z 15) +
      ((h-1)/(h+s-1)*z 3*z 3 +
      (2*h-2)/(h+s-1)*z 3*z 7)))) +
      ((((h-1)/(h+s-1)*z 3*z 11 +
      ((h^(2:ℕ)+h*s-h-s)/(4*s*(h+s-1))*z 4*z 4 +
      (3*h-3)/(2*(h+s-1))*z 4*z 6)) +
      ((h-1)/(h+s-1)*z 4*z 10 +
      ((h-1)/(s)*z 5*z 5 +
      (-h^(2:ℕ)+4*h*s+6*h-5)/(4*(h+s-1))*z 6*z 6))) +
      (((h^(2:ℕ)+2*h*s-1)/(h+s-1)*z 6*z 10 +
      ((2*h)/(h-1)*z 7*z 7 +
      (h^(2:ℕ)+2*h*s-1)/((h-1)*(h+s-1))*z 7*z 11)) +
      (((1-h)/(h+s-1)*z 7*z 12 +
      2*z 8*z 8) +
      (z 8*z 9 +
      -h*z 8*z 13)))))

theorem readCq0_0 (z : V) :
    quad 0 z (transport bx (second (metric s u) bx qx tx) 0 0) =
      Cq0_0 h s z := by
  have f := Normal.forcing spec 0
  simp [transport,Fin.sum_univ_three,left,right,labelCoeff,quad_mul,quad_b,
    gradient_lin spec z f,gradientLin,var_b,base_b,cylinderPoint,cylinderPolynomials,
    Cq0_0,readE0_0 spec e,readE1_0 spec e,E0_0,E1_0]
  have good : Check.Regular h s := regular spec e
  try simp only [flipScale,neg_neg]
  try simp only [gapValue spec e,ratioValue spec e,e,flipNegative h,flipDifference u,flipDifference s]
  try simp only [rightDifference spec e,difference spec e]
  try simp only [spectrumRight spec e]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
