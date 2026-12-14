import AppendixJ.ExactTop0_7
import AppendixJ.ExactTop0_9
import AppendixJ.ExactTop0_17
import AppendixJ.ExactTop1_2
import AppendixJ.ExactTop1_4
import AppendixJ.ExactTransport0_2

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

def T0_0 (a r : ℂ) (z : V) : ℂ :=
      ((((z 0*z 3 +
      (-a*z 0*z 4 +
      2*z 0*z 11)) +
      ((-a*z 1*z 3 +
      -3*a^(2:ℕ)*z 1*z 4) +
      (2*z 1*z 10 +
      2*a*z 1*z 11))) +
      ((3*z 1*z 15 +
      ((a^(2:ℕ)+1)*z 2*z 5 +
      (-3*r)/(2*a)*z 2*z 13)) +
      ((z 3*z 8 +
      3*z 3*z 9) +
      ((-a^(2:ℕ)-r)/(2*a^(2:ℕ))*z 3*z 13 +
      -3*a^(2:ℕ)*z 4*z 5)))) +
      (((3*a*z 4*z 8 +
      (-5*a*z 4*z 9 +
      (3*a^(2:ℕ)+3*r)/(2*a)*z 4*z 13)) +
      ((-z 5*z 6 +
      -2*a*z 5*z 7) +
      (-z 5*z 10 +
      z 5*z 15))) +
      (((-1)/(a)*z 6*z 8 +
      (-z 7*z 8 +
      (a^(2:ℕ)+r)/(a^(2:ℕ))*z 7*z 13)) +
      (((-1)/(a)*z 8*z 10 +
      (1)/(a)*z 8*z 14) +
      (3*z 9*z 11 +
      (a^(2:ℕ)+r)/(a^(2:ℕ))*z 11*z 13)))))

theorem readT0_0 (z : V) :
    quad a z (lastField (metric s u) bx qx tx 0 0) =
      T0_0 a r z := by
  dsimp only [lastField,terminal]
  simp only [map_add,map_smul,smul_eq_mul,readB0_7 c hr,readB0_9 c hr,readB0_17 c hr,readB1_2 c hr,readB1_4 c hr,readCq0_2 c hr]
  simp only [B0_7,B0_9,B0_17,B1_2,B1_4,T0_0,Cq0_2]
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
