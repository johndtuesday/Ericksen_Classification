import AppendixJ.ExactTop0_25
import AppendixJ.ExactTop2_9
import AppendixJ.ExactTop2_17
import AppendixJ.ExactTransport1_1
import AppendixJ.ExactTransport1_5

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

def T2_0 (a r : ℂ) (z : V) : ℂ :=
      ((((((6*r)/(a)*z 0*z 13 +
      (-3*a^(3:ℕ)-3*a)*z 1*z 5) +
      ((-3*a^(2:ℕ)-3)*z 1*z 8 +
      ((a^(4:ℕ)+a^(2:ℕ)*r-a^(2:ℕ)+r)/(a^(2:ℕ))*z 1*z 13 +
      (a^(3:ℕ)*r+a*r)/(2*(a^(2:ℕ)+r))*z 2*z 2))) +
      (((-a^(2:ℕ)-1)*z 2*z 3 +
      (a^(3:ℕ)+a)*z 2*z 4) +
      ((-a^(2:ℕ)-1)*z 2*z 7 +
      ((-a^(2:ℕ)-1)*z 2*z 11 +
      (-2*a^(2:ℕ))/(a^(2:ℕ)+r)*z 2*z 12)))) +
      (((-2*a*z 3*z 3 +
      6*a^(2:ℕ)*z 3*z 4) +
      ((a^(4:ℕ)+20*a^(2:ℕ)*r+r)/(a^(2:ℕ))*z 3*z 6 +
      (4*a*z 3*z 7 +
      -2*a*z 3*z 11))) +
      ((-2*z 3*z 14 +
      (-2*z 3*z 15 +
      (a^(5:ℕ)+a^(3:ℕ)*r+8*a^(3:ℕ)+a*r)/(2*r)*z 4*z 4)) +
      (-11*a*z 4*z 6 +
      ((-a^(4:ℕ)+8*a^(2:ℕ)*r+2*a^(2:ℕ)-r)/(r)*z 4*z 7 +
      15*a*z 4*z 10))))) +
      (((((-a^(4:ℕ)-a^(2:ℕ)*r+2*a^(2:ℕ)-r)/(r)*z 4*z 11 +
      -2*a^(2:ℕ)*z 4*z 12) +
      (-9*a*z 4*z 14 +
      ((a^(3:ℕ)+a)*z 5*z 5 +
      (a^(2:ℕ)+1)*z 5*z 8))) +
      (((3*a^(2:ℕ)+3)*z 5*z 9 +
      ((-a^(4:ℕ)-2*a^(2:ℕ)*r-r)/(a^(2:ℕ))*z 5*z 13 +
      (55*r)/(2*a)*z 6*z 6)) +
      (-12*z 6*z 7 +
      ((13*r)/(a)*z 6*z 10 +
      -9*z 6*z 11)))) +
      (((z 6*z 12 +
      -4*z 7*z 10) +
      (-a*z 7*z 12 +
      (-z 7*z 14 +
      -4*z 7*z 15))) +
      (((a^(2:ℕ)+r)/(2*a^(2:ℕ))*z 7*z 16 +
      ((-3*r)/(a)*z 8*z 13 +
      -2*z 10*z 11)) +
      (-z 10*z 12 +
      (-3*z 11*z 14 +
      z 12*z 14))))))

theorem readT2_0 (z : V) :
    quad a z (lastField (metric s u) bx qx tx 2 0) =
      T2_0 a r z := by
  dsimp only [lastField,terminal]
  simp only [map_add,map_smul,smul_eq_mul,readB0_25 c hr,readB2_9 c hr,readB2_17 c hr,readCq1_1 c hr,readCq1_5 c hr]
  simp only [B0_25,B2_9,B2_17,T2_0,Cq1_1,Cq1_5]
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
