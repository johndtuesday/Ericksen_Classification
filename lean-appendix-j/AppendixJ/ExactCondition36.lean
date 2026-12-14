import AppendixJ.ExactTop0_16
import AppendixJ.ExactTop2_2
import AppendixJ.ExactTop2_4
import AppendixJ.ExactTransport1_2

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

def H36 (a r : ℂ) (z : V) : ℂ :=
      ((((((2*r)/(a^(2:ℕ))*z 0*z 13 +
      (2*r)/(a)*z 1*z 13) +
      ((4*a*r)/(a^(2:ℕ)+r)*z 2*z 12 +
      (r)/(2*a^(2:ℕ))*z 2*z 16)) +
      ((2*a*z 3*z 4 +
      (4*r)/(a)*z 3*z 6) +
      ((2-2*r)*z 3*z 7 +
      ((-6*r)/(a)*z 3*z 10 +
      2*z 3*z 11)))) +
      ((((4*r)/(a)*z 3*z 14 +
      -4*a^(2:ℕ)*z 4*z 4) +
      (4*a*z 4*z 7 +
      7*z 4*z 10)) +
      ((9*a*z 4*z 11 +
      4*a*z 4*z 12) +
      (-3*z 4*z 14 +
      (5*z 4*z 15 +
      (-r)/(a)*z 5*z 13))))) +
      (((((12*r)/(a^(2:ℕ))*z 6*z 6 +
      (-2*r)/(a)*z 6*z 7) +
      ((-3*r)/(a^(2:ℕ))*z 6*z 10 +
      (3*r)/(a)*z 6*z 11)) +
      (((2*r)/(a)*z 6*z 12 +
      (3*r)/(a^(2:ℕ))*z 6*z 14) +
      ((r)/(a^(2:ℕ))*z 6*z 15 +
      ((a^(2:ℕ)*r+r^(2:ℕ))/(2*a^(4:ℕ))*z 6*z 16 +
      (-2*r)/(a)*z 7*z 10)))) +
      (((2*z 7*z 11 +
      4*z 7*z 12) +
      ((-r)/(a^(2:ℕ))*z 8*z 13 +
      (2*r)/(a^(2:ℕ))*z 9*z 13)) +
      (((-6*r)/(a^(2:ℕ))*z 10*z 10 +
      (4*r)/(a^(2:ℕ))*z 10*z 14) +
      (2*z 11*z 11 +
      (4*z 11*z 12 +
      (-a^(2:ℕ)*r-r^(2:ℕ))/(2*a^(4:ℕ))*z 13*z 13))))))

theorem readH36 (z : V) :
    quad a z (condition s u 36) =
      H36 a r z := by
  dsimp only [condition,Jet.residual]
  simp only [map_add,map_smul,smul_eq_mul,readB0_16 c hr,readB2_2 c hr,readB2_4 c hr,readCq1_2 c hr]
  simp only [B0_16,B2_2,B2_4,H36,Cq1_2]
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
