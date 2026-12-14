import AppendixJ.ExactTop1_11
import AppendixJ.ExactTop1_25
import AppendixJ.ExactTop2_26
import AppendixJ.ExactTransport2_5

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

def H44 (a r : ℂ) (z : V) : ℂ :=
      ((((((-8*a^(3:ℕ)-8*a)*z 0*z 5 +
      ((-8*a^(2:ℕ)-8)*z 0*z 8 +
      (-a^(4:ℕ)-a^(2:ℕ)*r-a^(2:ℕ)-r)/(a^(2:ℕ))*z 0*z 13)) +
      ((-a^(4:ℕ)-a^(2:ℕ)*r-a^(2:ℕ)-r)/(a)*z 1*z 13 +
      ((-a^(2:ℕ)-1)*z 2*z 10 +
      (-a^(3:ℕ)-a)*z 2*z 11))) +
      (((-3*a^(4:ℕ)-3*a^(2:ℕ)*r-5*a^(2:ℕ)-3*r)/(a^(2:ℕ)+r)*z 2*z 14 +
      ((-a^(2:ℕ)-1)*z 2*z 15 +
      (r+1)/(2)*z 2*z 16)) +
      ((-8*a^(2:ℕ)*z 3*z 3 +
      (-2*a^(5:ℕ)+2*a^(3:ℕ)*r-6*a^(3:ℕ)-2*a*r)/(r)*z 3*z 4) +
      ((-4*a^(4:ℕ)-6*a^(2:ℕ)*r-12*a^(2:ℕ)-4*r)/(a)*z 3*z 6 +
      (-2*a^(4:ℕ)-4*a^(2:ℕ)*r-6*a^(2:ℕ)-2*r)/(r)*z 3*z 7)))) +
      (((-14*a*z 3*z 10 +
      ((-2*a^(4:ℕ)-6*a^(2:ℕ)-2*r)/(r)*z 3*z 11 +
      4*a^(2:ℕ)*z 3*z 12)) +
      (2*a*z 3*z 14 +
      ((-24*a^(4:ℕ))/(r)*z 4*z 4 +
      44*a^(2:ℕ)*z 4*z 6))) +
      (((-2*a^(3:ℕ)*r-26*a^(3:ℕ))/(r)*z 4*z 7 +
      ((a^(4:ℕ)+3*a^(2:ℕ)*r-a^(2:ℕ)+r)/(r)*z 4*z 10 +
      (-a^(5:ℕ)-a^(3:ℕ)*r-25*a^(3:ℕ)-a*r)/(r)*z 4*z 11)) +
      (((4*a^(3:ℕ))/(r)*z 4*z 12 +
      (-a^(4:ℕ)+a^(2:ℕ)*r+a^(2:ℕ)-r)/(r)*z 4*z 14) +
      ((-a^(4:ℕ)-a^(2:ℕ)*r+a^(2:ℕ)-r)/(r)*z 4*z 15 +
      (a^(2:ℕ)+r)/(2)*z 4*z 16))))) +
      (((((-2*a^(4:ℕ)-2*a^(2:ℕ))*z 5*z 5 +
      ((4*a^(3:ℕ)+4*a)*z 5*z 8 +
      (-4*a^(3:ℕ)-4*a)*z 5*z 9)) +
      ((-a^(4:ℕ)-r)/(a)*z 5*z 13 +
      ((2-14*r)*z 6*z 6 +
      38*a*z 6*z 7))) +
      (((12-2*r)*z 6*z 10 +
      (16*a*z 6*z 11 +
      2*a*z 6*z 12)) +
      ((-8*z 6*z 14 +
      -4*z 6*z 15) +
      ((5*a^(2:ℕ)+5*r)/(2*a^(2:ℕ))*z 6*z 16 +
      (-4*a^(4:ℕ)+6*a^(2:ℕ)*r-8*a^(2:ℕ)-4*r)/(r)*z 7*z 7)))) +
      (((20*a*z 7*z 10 +
      ((-6*a^(4:ℕ)-8*a^(2:ℕ)*r-18*a^(2:ℕ)-6*r)/(r)*z 7*z 11 +
      (-6*a^(2:ℕ)*r+4*a^(2:ℕ))/(r)*z 7*z 12)) +
      ((-8*a*z 7*z 14 +
      (2*a^(2:ℕ)+2)*z 8*z 8) +
      ((-4*a^(2:ℕ)-4)*z 8*z 9 +
      (-3*a^(4:ℕ)-2*a^(2:ℕ)*r-3*a^(2:ℕ)-3*r)/(a^(2:ℕ))*z 8*z 13))) +
      (((a^(4:ℕ)+a^(2:ℕ)*r+a^(2:ℕ)+r)/(a^(2:ℕ))*z 9*z 13 +
      (6*z 10*z 10 +
      -6*z 10*z 14)) +
      (((-2*a^(4:ℕ)-2*a^(2:ℕ)*r-10*a^(2:ℕ)-2*r)/(r)*z 11*z 11 +
      (-2*a^(2:ℕ)*r+4*a^(2:ℕ))/(r)*z 11*z 12) +
      ((a^(2:ℕ)*r+4*a^(2:ℕ)+r^(2:ℕ)+4*r)/(2*a^(2:ℕ))*z 13*z 13 +
      8*z 14*z 14))))))

theorem readH44 (z : V) :
    quad a z (condition s u 44) =
      H44 a r z := by
  dsimp only [condition,Jet.residual]
  simp only [map_add,map_smul,smul_eq_mul,readB1_11 c hr,readB1_25 c hr,readB2_26 c hr,readCq2_5 c hr]
  simp only [B1_11,B1_25,B2_26,H44,Cq2_5]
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
