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

def Cq0_0 (a r : ℂ) (z : V) : ℂ :=
      (((((-2*z 0*z 0 +
      -6*a*z 0*z 1) +
      (-4*a*z 0*z 5 +
      (4*z 0*z 8 +
      -2*z 0*z 9))) +
      (((-a^(2:ℕ)-r)/(a^(2:ℕ))*z 0*z 13 +
      (-2*a^(2:ℕ)*z 1*z 1 +
      -5*a^(2:ℕ)*z 1*z 5)) +
      (7*a*z 1*z 8 +
      (-2*a*z 1*z 9 +
      (-a^(2:ℕ)-r)/(a)*z 1*z 13)))) +
      ((((a^(2:ℕ)*r+2*a^(2:ℕ))/(a^(2:ℕ)+r)*z 2*z 2 +
      -2*a*z 2*z 3) +
      (3*a^(2:ℕ)*z 2*z 4 +
      (-4*z 2*z 6 +
      3*a*z 2*z 7))) +
      ((-4*z 2*z 10 +
      (4*a*z 2*z 11 +
      2*z 2*z 14)) +
      (z 2*z 15 +
      ((a^(2:ℕ))/(a^(2:ℕ)+1)*z 3*z 3 +
      (2*a^(3:ℕ))/(a^(2:ℕ)+1)*z 3*z 4))))) +
      (((((-a*r-a)/(a^(2:ℕ)+1)*z 3*z 6 +
      (2*a^(2:ℕ))/(a^(2:ℕ)+1)*z 3*z 7) +
      ((-a)/(a^(2:ℕ)+1)*z 3*z 10 +
      ((a^(2:ℕ))/(a^(2:ℕ)+1)*z 3*z 11 +
      (a)/(a^(2:ℕ)+1)*z 3*z 14))) +
      (((2*a^(6:ℕ)+2*a^(4:ℕ)*r+2*a^(2:ℕ)*r)/(r*(a^(2:ℕ)+1))*z 4*z 4 +
      ((4*a^(2:ℕ))/(a^(2:ℕ)+1)*z 4*z 6 +
      (3*a^(5:ℕ)+2*a^(3:ℕ)*r+2*a^(3:ℕ)+3*a*r)/(r*(a^(2:ℕ)+1))*z 4*z 7)) +
      ((a^(2:ℕ))/(a^(2:ℕ)+1)*z 4*z 10 +
      ((a^(5:ℕ)+a^(3:ℕ)*r+a*r)/(r*(a^(2:ℕ)+1))*z 4*z 11 +
      a^(2:ℕ)*z 5*z 5)))) +
      (((-4*a*z 5*z 8 +
      ((a^(4:ℕ)-a^(2:ℕ)*r+a^(2:ℕ)+r)/(a^(2:ℕ)*(a^(2:ℕ)+1))*z 6*z 6 +
      (2*a)/(a^(2:ℕ)+1)*z 6*z 7)) +
      ((2*a^(4:ℕ)+a^(2:ℕ)*r+2*a^(2:ℕ)+2*r)/(a^(2:ℕ)*(a^(2:ℕ)+1))*z 6*z 10 +
      ((a)/(a^(2:ℕ)+1)*z 6*z 11 +
      (2*a^(4:ℕ)+3*a^(2:ℕ)*r+2*a^(2:ℕ)+2*r)/(r*(a^(2:ℕ)+1))*z 7*z 7))) +
      (((a)/(a^(2:ℕ)+1)*z 7*z 10 +
      ((2*a^(4:ℕ)+a^(2:ℕ)*r+2*a^(2:ℕ)+2*r)/(r*(a^(2:ℕ)+1))*z 7*z 11 +
      (-a^(2:ℕ))/(a^(2:ℕ)+1)*z 7*z 12)) +
      (2*z 8*z 8 +
      (z 8*z 9 +
      (-a^(2:ℕ)-r)/(a^(2:ℕ))*z 8*z 13))))))

theorem readCq0_0 (z : V) :
    quad a z (transport bx (second (metric s u) bx qx tx) 0 0) =
      Cq0_0 a r z := by
  have f := Normal.forcing c.spec a
  simp [transport,Fin.sum_univ_three,left,right,labelCoeff,quad_mul,quad_b,
    gradient_lin c.spec z f,gradientLin,var_b,base_b,cylinderPoint,cylinderPolynomials,
    Cq0_0,readE0_0 c hr,readE1_0 c hr,E0_0,E1_0]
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
