import AppendixJ.ExactTop0_11
import AppendixJ.ExactTop0_25
import AppendixJ.ExactTop1_12
import AppendixJ.ExactTop1_16
import AppendixJ.ExactTop2_3
import AppendixJ.ExactTop2_7
import AppendixJ.ExactTransport1_5
import AppendixJ.ExactTransport2_3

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

def H42 (a r : ℂ) (z : V) : ℂ :=
      ((((((2*a^(2:ℕ)+2)*z 2*z 3 +
      (2*a^(3:ℕ)+2*a)/(r)*z 2*z 4) +
      ((2*a^(2:ℕ)+2)/(a)*z 2*z 6 +
      (2*a^(2:ℕ)+2)/(r)*z 2*z 7)) +
      (((2*a^(2:ℕ)+2)/(a)*z 2*z 10 +
      (2*a^(2:ℕ)+2)/(r)*z 2*z 11) +
      ((2*a^(2:ℕ))/(a^(2:ℕ)+r)*z 2*z 12 +
      (-2*a)/(a^(2:ℕ)+r)*z 2*z 14))) +
      (((-6*a*z 3*z 3 +
      -6*a^(2:ℕ)*z 3*z 4) +
      ((-2*a^(4:ℕ)-6*a^(2:ℕ)*r-2*r)/(a^(2:ℕ))*z 3*z 6 +
      -4*z 3*z 10)) +
      ((-8*a*z 3*z 11 +
      -10*a*z 3*z 12) +
      (2*z 3*z 14 +
      -2*z 3*z 15)))) +
      (((((-a^(2:ℕ)-r)/(a^(2:ℕ))*z 3*z 16 +
      (12*a^(3:ℕ))/(r)*z 4*z 4) +
      ((-2*a^(4:ℕ)-12*a^(2:ℕ)*r-2*a^(2:ℕ)-2*r)/(a*r)*z 4*z 6 +
      (4*a^(2:ℕ))/(r)*z 4*z 7)) +
      ((-6*a*z 4*z 10 +
      (4*a^(2:ℕ))/(r)*z 4*z 11) +
      (z 5*z 13 +
      (-2*a^(4:ℕ)-6*a^(2:ℕ)*r-2*a^(2:ℕ)-2*r)/(a^(3:ℕ))*z 6*z 6))) +
      ((((-2*a^(4:ℕ)-6*a^(2:ℕ)*r-2*a^(2:ℕ)-2*r)/(a^(2:ℕ)*r)*z 6*z 7 +
      (-2*a^(4:ℕ)-6*a^(2:ℕ)*r-2*a^(2:ℕ)-2*r)/(a^(3:ℕ))*z 6*z 10) +
      ((-2*a^(4:ℕ)-2*a^(2:ℕ)-2*r)/(a^(2:ℕ)*r)*z 6*z 11 +
      -2*z 6*z 12)) +
      (((2)/(a)*z 6*z 14 +
      (1)/(a)*z 8*z 13) +
      (-2*z 10*z 11 +
      -6*z 10*z 12)))))

theorem readH42 (z : V) :
    quad a z (condition s u 42) =
      H42 a r z := by
  dsimp only [condition,Jet.residual]
  simp only [map_add,map_smul,smul_eq_mul,readB0_11 c hr,readB0_25 c hr,readB1_12 c hr,readB1_16 c hr,readB2_3 c hr,readB2_7 c hr,readCq1_5 c hr,readCq2_3 c hr]
  simp only [B0_11,B0_25,B1_12,B1_16,B2_3,B2_7,H42,Cq1_5,Cq2_3]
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
