import AppendixJ.ExactPolar
import AppendixJ.ExactDomain
import AppendixJ.NormalForcing
import AppendixJ.ExactRestore0
import AppendixJ.ExactRestore1

namespace Ericksen.AppendixJ.Exact
open MvPolynomial Jet Section Pivot Normal Quadratic Minus
noncomputable section
set_option maxHeartbeats 42000000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ
variable {s u a r : ℂ}

variable (c : Domain s u a) (hr : radius s a = r)
include c hr

def Cq0_3 (a r : ℂ) (z : V) : ℂ :=
      (((((2)/(a)*z 0*z 14 +
      -2*z 1*z 14) +
      ((a^(2:ℕ)+r)/(2*a^(2:ℕ))*z 1*z 16 +
      (-a^(2:ℕ)-1)/(a)*z 2*z 8)) +
      (((a^(4:ℕ)+2*a^(2:ℕ)*r+r)/(2*a^(3:ℕ))*z 2*z 13 +
      z 3*z 8) +
      ((a^(2:ℕ)+r)/(a^(2:ℕ))*z 3*z 13 +
      (-a*z 4*z 8 +
      (2*a^(2:ℕ)+2*r)/(a)*z 4*z 13)))) +
      (((3*a*z 5*z 12 +
      z 5*z 14) +
      ((a^(4:ℕ)+a^(2:ℕ)*r+2*a^(2:ℕ)+r)/(a^(3:ℕ))*z 6*z 8 +
      (a^(2:ℕ)+r)/(2*a^(3:ℕ))*z 6*z 13)) +
      ((-z 7*z 8 +
      (a^(2:ℕ)+r)/(2*a^(2:ℕ))*z 7*z 13) +
      ((1)/(a)*z 8*z 10 +
      (-z 8*z 11 +
      2*z 8*z 12)))))

theorem readCq0_3 (z : V) :
    quad a z (transport bx (second (metric s u) bx qx tx) 0 3) =
      Cq0_3 a r z := by
  have f := Normal.forcing c.spec a
  simp [transport,Fin.sum_univ_three,left,right,labelCoeff,quad_mul,quad_b,
    gradient_lin c.spec z f,gradientLin,var_b,base_b,cylinderPoint,cylinderPolynomials,
    Cq0_3,readE0_3 c hr,readE1_3 c hr,E0_3,E1_3]
  have good : Regular a r := regular c hr
  try simp only [flipScale,neg_neg]
  try simp only [scaleDifference c hr,scaleNegative c hr,flipDifference u,flipDifference s]
  try simp only [scaleValue c hr,c.m,c.p,hr]
  try simp only [leftDifference c hr,rightDifference c hr,difference c hr]
  try simp only [spectrumLeft c hr,spectrumRight c hr]
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

end
end Ericksen.AppendixJ.Exact
