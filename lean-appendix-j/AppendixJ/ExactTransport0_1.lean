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

def Cq0_1 (a r : ℂ) (z : V) : ℂ :=
      (((((-a*z 0*z 3 +
      -3*a^(2:ℕ)*z 0*z 4) +
      (-2*z 0*z 6 +
      -2*a*z 0*z 7)) +
      ((-2*z 0*z 10 +
      4*a*z 0*z 11) +
      (2*a*z 0*z 12 +
      -z 0*z 14))) +
      (((z 0*z 15 +
      (a^(2:ℕ)+r)/(2*a^(2:ℕ))*z 0*z 16) +
      ((-2*a^(3:ℕ))/(r)*z 1*z 4 +
      -3*a*z 1*z 6)) +
      (((-a^(2:ℕ)*r-6*a^(2:ℕ))/(r)*z 1*z 7 +
      -2*a*z 1*z 10) +
      ((-4*a^(2:ℕ))/(r)*z 1*z 11 +
      -a*z 1*z 14)))) +
      (((((-a^(2:ℕ)-1)*z 2*z 8 +
      (-1)/(2)*z 2*z 13) +
      (2*a^(2:ℕ)*z 3*z 5 +
      -3*a*z 3*z 8)) +
      ((a*z 3*z 9 +
      (3*a^(2:ℕ)+3*r)/(2*a)*z 3*z 13) +
      ((2*a^(2:ℕ))/(r)*z 4*z 9 +
      -a*z 5*z 6))) +
      ((((2*a^(2:ℕ))/(r)*z 5*z 7 +
      2*a*z 5*z 10) +
      (a*z 5*z 14 +
      (a^(4:ℕ)+a^(2:ℕ)*r+2*a^(2:ℕ)+r)/(a^(2:ℕ))*z 6*z 8)) +
      ((-z 6*z 9 +
      -a*z 7*z 8) +
      (z 8*z 10 +
      (-a*z 8*z 11 +
      a*z 8*z 12))))))

theorem readCq0_1 (z : V) :
    quad a z (transport bx (second (metric s u) bx qx tx) 0 1) =
      Cq0_1 a r z := by
  have f := Normal.forcing c.spec a
  simp [transport,Fin.sum_univ_three,left,right,labelCoeff,quad_mul,quad_b,
    gradient_lin c.spec z f,gradientLin,var_b,base_b,cylinderPoint,cylinderPolynomials,
    Cq0_1,readE0_1 c hr,readE1_1 c hr,E0_1,E1_1]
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
