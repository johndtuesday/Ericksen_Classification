import AppendixJ.ExactTop0_11
import AppendixJ.ExactTop0_25
import AppendixJ.ExactTop2_17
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

def T2_1 (a r : ℂ) (z : V) : ℂ :=
      ((((((-16*a^(4:ℕ)-16*a^(2:ℕ))/(a^(2:ℕ)+r)*z 0*z 5 +
      (-16*a^(3:ℕ)-16*a)/(a^(2:ℕ)+r)*z 0*z 8) +
      ((-4*a^(2:ℕ)-4)/(a)*z 0*z 13 +
      ((-4*a^(2:ℕ)-4)*z 1*z 13 +
      (-4*a^(3:ℕ)-4*a)/(a^(2:ℕ)+r)*z 2*z 10))) +
      (((4*a^(4:ℕ)+4*a^(2:ℕ))/(a^(2:ℕ)+r)*z 2*z 11 +
      ((-4*a^(3:ℕ))/((a^(2:ℕ)+r)^(2:ℕ))*z 2*z 14 +
      (-12*a^(3:ℕ))/(a^(2:ℕ)+r)*z 3*z 3)) +
      ((28*a^(4:ℕ))/(a^(2:ℕ)+r)*z 3*z 4 +
      ((-4*a^(4:ℕ)-32*a^(2:ℕ)*r-20*a^(2:ℕ)-4*r)/(a^(2:ℕ)+r)*z 3*z 6 +
      (-8*a^(3:ℕ))/(a^(2:ℕ)+r)*z 3*z 7)))) +
      ((((-28*a^(2:ℕ))/(a^(2:ℕ)+r)*z 3*z 10 +
      ((-8*a^(3:ℕ))/(a^(2:ℕ)+r)*z 3*z 11 +
      (-20*a^(3:ℕ))/(a^(2:ℕ)+r)*z 3*z 12)) +
      ((16*a^(2:ℕ))/(a^(2:ℕ)+r)*z 3*z 14 +
      ((-8*a^(2:ℕ))/(a^(2:ℕ)+r)*z 3*z 15 +
      -9*z 3*z 16))) +
      (((-16*a^(5:ℕ))/(r*(a^(2:ℕ)+r))*z 4*z 4 +
      ((68*a^(3:ℕ))/(a^(2:ℕ)+r)*z 4*z 6 +
      (4*a^(6:ℕ)-16*a^(4:ℕ)*r-8*a^(4:ℕ)+4*a^(2:ℕ)*r)/(r*(a^(2:ℕ)+r))*z 4*z 7)) +
      ((8*a^(3:ℕ))/(a^(2:ℕ)+r)*z 4*z 10 +
      ((4*a^(6:ℕ)+4*a^(4:ℕ)*r-8*a^(4:ℕ)+4*a^(2:ℕ)*r)/(r*(a^(2:ℕ)+r))*z 4*z 11 +
      (4*a^(4:ℕ))/(a^(2:ℕ)+r)*z 4*z 12))))) +
      (((((12*a^(3:ℕ))/(a^(2:ℕ)+r)*z 4*z 14 +
      (-8*a^(4:ℕ)-8*a^(2:ℕ))/(a^(2:ℕ)+r)*z 5*z 9) +
      ((3*a^(4:ℕ)+5*a^(2:ℕ)*r+5*a^(2:ℕ)+3*r)/(a^(2:ℕ)+r)*z 5*z 13 +
      ((-52*a*r)/(a^(2:ℕ)+r)*z 6*z 6 +
      (32*a^(2:ℕ))/(a^(2:ℕ)+r)*z 6*z 7))) +
      (((4*a^(4:ℕ)-24*a^(2:ℕ)*r+4*a^(2:ℕ)+4*r)/(a*(a^(2:ℕ)+r))*z 6*z 10 +
      ((28*a^(2:ℕ))/(a^(2:ℕ)+r)*z 6*z 11 +
      (-12*a^(2:ℕ))/(a^(2:ℕ)+r)*z 6*z 12)) +
      ((-2*a^(2:ℕ)-2)/(a)*z 6*z 14 +
      ((4*a^(3:ℕ))/(a^(2:ℕ)+r)*z 7*z 7 +
      (16*a^(2:ℕ))/(a^(2:ℕ)+r)*z 7*z 10)))) +
      ((((-8*a^(3:ℕ))/(a^(2:ℕ)+r)*z 7*z 11 +
      ((-8*a^(3:ℕ))/(a^(2:ℕ)+r)*z 7*z 12 +
      (-4*a^(2:ℕ))/(a^(2:ℕ)+r)*z 7*z 14)) +
      ((4*a^(2:ℕ))/(a^(2:ℕ)+r)*z 7*z 15 +
      (-3*z 7*z 16 +
      (8*a^(3:ℕ)+8*a)/(a^(2:ℕ)+r)*z 8*z 8))) +
      (((-8*a^(3:ℕ)-8*a)/(a^(2:ℕ)+r)*z 8*z 9 +
      ((-11*a^(4:ℕ)-9*a^(2:ℕ)*r-11*a^(2:ℕ)-11*r)/(a*(a^(2:ℕ)+r))*z 8*z 13 +
      (-4*a^(2:ℕ))/(a^(2:ℕ)+r)*z 10*z 11)) +
      ((-20*a^(2:ℕ))/(a^(2:ℕ)+r)*z 10*z 12 +
      ((8*a^(2:ℕ))/(a^(2:ℕ)+r)*z 11*z 14 +
      (-8*a^(2:ℕ))/(a^(2:ℕ)+r)*z 12*z 14))))))

theorem readT2_1 (z : V) :
    quad a z (lastField (metric s u) bx qx tx 2 1) =
      T2_1 a r z := by
  dsimp only [lastField,terminal]
  simp only [map_add,map_smul,smul_eq_mul,readB0_11 c hr,readB0_25 c hr,readB2_17 c hr,readCq1_5 c hr]
  simp only [B0_11,B0_25,B2_17,T2_1,Cq1_5]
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
