import AppendixJ.ExactTop0_0
import AppendixJ.ExactTop0_8
import AppendixJ.ExactTop1_1
import AppendixJ.ExactTransport0_0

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

def H33 (a r : ℂ) (z : V) : ℂ :=
      ((((((8*z 0*z 0 +
      16*a*z 0*z 1) +
      (-4*a*z 0*z 5 +
      4*z 0*z 8)) +
      ((16*z 0*z 9 +
      (a^(2:ℕ)+r)/(a^(2:ℕ))*z 0*z 13) +
      (8*a^(2:ℕ)*z 1*z 1 +
      -4*a^(2:ℕ)*z 1*z 5))) +
      (((4*a*z 1*z 8 +
      16*a*z 1*z 9) +
      ((a^(2:ℕ)+r)/(a)*z 1*z 13 +
      (6*a^(2:ℕ)*r+6*a^(2:ℕ))/(a^(2:ℕ)+r)*z 2*z 2)) +
      ((-8*a*z 2*z 3 +
      12*a^(2:ℕ)*z 2*z 4) +
      (-12*z 2*z 6 +
      8*a*z 2*z 7)))) +
      ((((-19*z 2*z 10 +
      37*a*z 2*z 11) +
      (8*a*z 2*z 12 +
      7*z 2*z 14)) +
      ((9*z 2*z 15 +
      (a^(2:ℕ)+r)/(a^(2:ℕ))*z 2*z 16) +
      ((8*a^(4:ℕ)+12*a^(2:ℕ)*r+12*a^(2:ℕ)+8*r)/(a^(2:ℕ)+1)*z 3*z 3 +
      (2*a^(5:ℕ)+2*a^(3:ℕ)+2*a*r)/(r*(a^(2:ℕ)+1))*z 3*z 4))) +
      ((((10*a^(4:ℕ)+18*a^(2:ℕ)*r+8*a^(2:ℕ)+10*r)/(a*(a^(2:ℕ)+1))*z 3*z 6 +
      (4*a^(4:ℕ)*r+2*a^(4:ℕ)+2*a^(2:ℕ)*r^(2:ℕ)+12*a^(2:ℕ)*r+2*a^(2:ℕ)+4*r^(2:ℕ)+2*r)/(r*(a^(2:ℕ)+1))*z 3*z 7) +
      ((16*a^(4:ℕ)+22*a^(2:ℕ)*r+14*a^(2:ℕ)+16*r)/(a*(a^(2:ℕ)+1))*z 3*z 10 +
      (2*a^(2:ℕ)+2*r)/(r)*z 3*z 11)) +
      (((-4*a^(2:ℕ))/(a^(2:ℕ)+1)*z 3*z 12 +
      (-4*a^(4:ℕ)-4*a^(2:ℕ)*r+2*a^(2:ℕ)-4*r)/(a*(a^(2:ℕ)+1))*z 3*z 14) +
      ((8*a^(6:ℕ)+6*a^(4:ℕ)*r+12*a^(4:ℕ)+8*a^(2:ℕ)*r)/(r*(a^(2:ℕ)+1))*z 4*z 4 +
      ((-4*a^(2:ℕ))/(a^(2:ℕ)+1)*z 4*z 6 +
      (22*a^(5:ℕ)+18*a^(3:ℕ)*r+28*a^(3:ℕ)+22*a*r)/(r*(a^(2:ℕ)+1))*z 4*z 7)))))) +
      ((((((-a^(4:ℕ)-2*a^(2:ℕ)*r-r)/(r*(a^(2:ℕ)+1))*z 4*z 10 +
      (23*a^(5:ℕ)+16*a^(3:ℕ)*r+26*a^(3:ℕ)+23*a*r)/(r*(a^(2:ℕ)+1))*z 4*z 11) +
      ((-4*a^(3:ℕ))/(a^(2:ℕ)+1)*z 4*z 12 +
      (a^(4:ℕ)+2*a^(2:ℕ)*r+r)/(r*(a^(2:ℕ)+1))*z 4*z 14)) +
      (((a^(4:ℕ)+r)/(r*(a^(2:ℕ)+1))*z 4*z 15 +
      (-a^(2:ℕ)-r)/(2*(a^(2:ℕ)+1))*z 4*z 16) +
      (14*a^(2:ℕ)*z 5*z 5 +
      -28*a*z 5*z 8))) +
      (((8*a*z 5*z 9 +
      (7*a^(2:ℕ)+7*r)/(a)*z 5*z 13) +
      ((8*a^(4:ℕ)+12*a^(2:ℕ)*r+6*a^(2:ℕ)+8*r)/(a^(2:ℕ)*(a^(2:ℕ)+1))*z 6*z 6 +
      (4*a^(4:ℕ)+2*a^(2:ℕ)*r+4*r)/(a*(a^(2:ℕ)+1))*z 6*z 7)) +
      (((16*a^(4:ℕ)+21*a^(2:ℕ)*r+11*a^(2:ℕ)+16*r)/(a^(2:ℕ)*(a^(2:ℕ)+1))*z 6*z 10 +
      (-6*a^(4:ℕ)-3*a^(2:ℕ)*r-5*a^(2:ℕ)-6*r)/(a*(a^(2:ℕ)+1))*z 6*z 11) +
      ((-4*a^(4:ℕ)-2*a^(2:ℕ)*r-4*a^(2:ℕ)-4*r)/(a*(a^(2:ℕ)+1))*z 6*z 12 +
      (-2*a^(4:ℕ)-3*a^(2:ℕ)*r+a^(2:ℕ)-2*r)/(a^(2:ℕ)*(a^(2:ℕ)+1))*z 6*z 14)))) +
      (((((-2*a^(4:ℕ)-a^(2:ℕ)*r-a^(2:ℕ)-2*r)/(a^(2:ℕ)*(a^(2:ℕ)+1))*z 6*z 15 +
      (-2*a^(6:ℕ)-3*a^(4:ℕ)*r-2*a^(4:ℕ)-a^(2:ℕ)*r^(2:ℕ)-4*a^(2:ℕ)*r-2*r^(2:ℕ))/(2*a^(4:ℕ)*(a^(2:ℕ)+1))*z 6*z 16) +
      ((12*a^(4:ℕ)+14*a^(2:ℕ)*r+14*a^(2:ℕ)+12*r)/(r*(a^(2:ℕ)+1))*z 7*z 7 +
      (4*a^(4:ℕ)+2*a^(2:ℕ)*r+2*a^(2:ℕ)+4*r)/(a*(a^(2:ℕ)+1))*z 7*z 10)) +
      (((22*a^(4:ℕ)+18*a^(2:ℕ)*r+26*a^(2:ℕ)+22*r)/(r*(a^(2:ℕ)+1))*z 7*z 11 +
      (-6*a^(2:ℕ))/(a^(2:ℕ)+1)*z 7*z 12) +
      ((4*a)/(a^(2:ℕ)+1)*z 7*z 14 +
      14*z 8*z 8))) +
      (((-8*z 8*z 9 +
      (-7*a^(2:ℕ)-7*r)/(a^(2:ℕ))*z 8*z 13) +
      (8*z 9*z 9 +
      (3*a^(2:ℕ)+3*r)/(a^(2:ℕ))*z 9*z 13)) +
      (((8*a^(4:ℕ)+10*a^(2:ℕ)*r+6*a^(2:ℕ)+8*r)/(a^(2:ℕ)*(a^(2:ℕ)+1))*z 10*z 10 +
      (-4*a^(4:ℕ)-4*a^(2:ℕ)*r-2*a^(2:ℕ)-4*r)/(a^(2:ℕ)*(a^(2:ℕ)+1))*z 10*z 14) +
      ((10*a^(4:ℕ)+8*a^(2:ℕ)*r+12*a^(2:ℕ)+10*r)/(r*(a^(2:ℕ)+1))*z 11*z 11 +
      ((-2*a^(2:ℕ))/(a^(2:ℕ)+1)*z 11*z 12 +
      (a^(4:ℕ)+2*a^(2:ℕ)*r+r^(2:ℕ))/(a^(4:ℕ))*z 13*z 13)))))))

theorem readH33 (z : V) :
    quad a z (condition s u 33) =
      H33 a r z := by
  dsimp only [condition,Jet.residual]
  simp only [map_add,map_smul,smul_eq_mul,readB0_0 c hr,readB0_8 c hr,readB1_1 c hr,readCq0_0 c hr]
  simp only [B0_0,B0_8,B1_1,H33,Cq0_0]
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
