import AppendixJ.ExactTop0_4
import AppendixJ.ExactTop0_26
import AppendixJ.ExactTop1_9
import AppendixJ.ExactTop1_17
import AppendixJ.ExactTransport0_1
import AppendixJ.ExactTransport0_5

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

def T1_0 (a r : ℂ) (z : V) : ℂ :=
      (((((-6*a*z 0*z 3 +
      ((4*a^(2:ℕ))/(r)*z 0*z 4 +
      -9*z 0*z 6)) +
      (-a*z 0*z 7 +
      (-8*z 0*z 10 +
      -18*a*z 0*z 11))) +
      ((-12*a*z 0*z 12 +
      (6*z 0*z 14 +
      -7*z 0*z 15)) +
      ((-2*a^(2:ℕ)-2*r)/(a^(2:ℕ))*z 0*z 16 +
      (-8*a^(2:ℕ)*z 1*z 3 +
      (6*a^(3:ℕ))/(r)*z 1*z 4)))) +
      (((-9*a*z 1*z 6 +
      ((-3*a^(2:ℕ)*r+6*a^(2:ℕ))/(r)*z 1*z 7 +
      -8*a*z 1*z 10)) +
      ((4*a^(2:ℕ))/(r)*z 1*z 11 +
      (-2*a^(2:ℕ)*z 1*z 12 +
      6*a*z 1*z 14))) +
      (((2*a^(2:ℕ)+2)*z 2*z 8 +
      ((-2*a^(4:ℕ)-a^(2:ℕ)*r-4*a^(2:ℕ)-2*r)/(2*a^(2:ℕ))*z 2*z 13 +
      -11*a^(2:ℕ)*z 3*z 5)) +
      (14*a*z 3*z 8 +
      (-10*a*z 3*z 9 +
      (-6*a^(2:ℕ)-6*r)/(a)*z 3*z 13))))) +
      (((((-2*a^(5:ℕ)-a^(3:ℕ)*r-2*a^(3:ℕ)-2*a*r)/(r)*z 4*z 5 +
      ((-a^(2:ℕ)*r-2*a^(2:ℕ))/(r)*z 4*z 8 +
      (2*a^(2:ℕ))/(r)*z 4*z 9)) +
      ((a^(2:ℕ)*r+2*a^(2:ℕ)+r^(2:ℕ)+2*r)/(2*r)*z 4*z 13 +
      (-4*a*z 5*z 6 +
      (-2*a^(4:ℕ)-6*a^(2:ℕ)*r-6*a^(2:ℕ)-2*r)/(r)*z 5*z 7))) +
      ((-8*a*z 5*z 10 +
      ((-2*a^(4:ℕ)-3*a^(2:ℕ)*r-4*a^(2:ℕ)-2*r)/(r)*z 5*z 11 +
      3*a^(2:ℕ)*z 5*z 12)) +
      (-6*a*z 5*z 14 +
      ((-4*a^(4:ℕ)-4*a^(2:ℕ)*r-2*a^(2:ℕ)-4*r)/(a^(2:ℕ))*z 6*z 8 +
      -9*z 6*z 9)))) +
      ((((-2*a^(2:ℕ)-2*r)/(a^(2:ℕ))*z 6*z 13 +
      (5*a*z 7*z 8 +
      -5*a*z 7*z 9)) +
      ((-3*a^(2:ℕ)-3*r)/(2*a)*z 7*z 13 +
      (6*z 8*z 10 +
      5*a*z 8*z 11))) +
      ((-8*a*z 8*z 12 +
      (4*z 8*z 14 +
      2*z 8*z 15)) +
      (((-a^(2:ℕ)-r)/(a^(2:ℕ))*z 8*z 16 +
      -11*z 9*z 10) +
      (z 9*z 14 +
      (-a^(2:ℕ)-r)/(a^(2:ℕ))*z 13*z 14))))))

theorem readT1_0 (z : V) :
    quad a z (lastField (metric s u) bx qx tx 1 0) =
      T1_0 a r z := by
  dsimp only [lastField,terminal]
  simp only [map_add,map_smul,smul_eq_mul,readB0_4 c hr,readB0_26 c hr,readB1_9 c hr,readB1_17 c hr,readCq0_1 c hr,readCq0_5 c hr]
  simp only [B0_4,B0_26,B1_9,B1_17,T1_0,Cq0_1,Cq0_5]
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
