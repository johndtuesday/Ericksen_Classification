import AppendixJ.ExactTop0_3
import AppendixJ.ExactTop0_7
import AppendixJ.ExactTop0_17
import AppendixJ.ExactTop1_14
import AppendixJ.ExactTransport0_3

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

def T0_1 (a r : ℂ) (z : V) : ℂ :=
      (((2*z 1*z 16 +
      ((2*a^(2:ℕ)+2)/(a)*z 2*z 13 +
      (4*a^(4:ℕ)+4*a^(2:ℕ)*r+4*r)/(a^(2:ℕ)+r)*z 3*z 8)) +
      (((-4*a^(3:ℕ))/(r*(a^(2:ℕ)+r))*z 4*z 8 +
      -10*a*z 4*z 13) +
      ((-2*a^(2:ℕ)-2)*z 5*z 6 +
      2*z 5*z 16))) +
      ((((2*a^(4:ℕ)+2*a^(2:ℕ)*r-2*a^(2:ℕ)+2*r)/(a*(a^(2:ℕ)+r))*z 6*z 8 +
      (-a^(4:ℕ)-a^(2:ℕ)*r-a^(2:ℕ)-r)/(a^(3:ℕ))*z 6*z 13) +
      ((-4*a^(2:ℕ))/(r*(a^(2:ℕ)+r))*z 7*z 8 +
      2*z 7*z 13)) +
      (((4*a^(4:ℕ)+4*a^(2:ℕ)*r+4*r)/(a*(a^(2:ℕ)+r))*z 8*z 10 +
      (-4*a^(2:ℕ))/(r*(a^(2:ℕ)+r))*z 8*z 11) +
      (2*z 11*z 13 +
      -z 12*z 13))))

theorem readT0_1 (z : V) :
    quad a z (lastField (metric s u) bx qx tx 0 1) =
      T0_1 a r z := by
  dsimp only [lastField,terminal]
  simp only [map_add,map_smul,smul_eq_mul,readB0_3 c hr,readB0_7 c hr,readB0_17 c hr,readB1_14 c hr,readCq0_3 c hr]
  simp only [B0_3,B0_7,B0_17,B1_14,T0_1,Cq0_3]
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
