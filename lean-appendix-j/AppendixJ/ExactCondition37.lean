import AppendixJ.ExactTop0_12
import AppendixJ.ExactTop0_16
import AppendixJ.ExactTop2_14
import AppendixJ.ExactTransport1_3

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

def H37 (a r : ℂ) (z : V) : ℂ :=
      ((((((-8*a^(2:ℕ)-8)/(a)*z 0*z 5 +
      ((-8*a^(2:ℕ)-8)/(a^(2:ℕ))*z 0*z 8 +
      (-3*a^(4:ℕ)-3*a^(2:ℕ)*r-3*a^(2:ℕ)-3*r)/(a^(4:ℕ))*z 0*z 13)) +
      ((-3*a^(4:ℕ)-3*a^(2:ℕ)*r-3*a^(2:ℕ)-3*r)/(a^(3:ℕ))*z 1*z 13 +
      ((-a^(2:ℕ)-1)/(a^(2:ℕ))*z 2*z 10 +
      (-a^(2:ℕ)-1)/(a)*z 2*z 11))) +
      (((-4*a^(4:ℕ)-4*a^(2:ℕ)*r-6*a^(2:ℕ)-4*r)/(a*(a^(2:ℕ)+r))*z 2*z 12 +
      ((a^(2:ℕ)+1)/(a^(2:ℕ))*z 2*z 14 +
      (-a^(2:ℕ)-1)/(a^(2:ℕ))*z 2*z 15)) +
      (((-a^(4:ℕ)-2*a^(2:ℕ)-r)/(2*a^(4:ℕ))*z 2*z 16 +
      (-4*a^(4:ℕ)-12*a^(2:ℕ)*r+4*a^(2:ℕ)-4*r)/(a^(2:ℕ))*z 3*z 3) +
      (32*a*z 3*z 4 +
      (-4*a^(4:ℕ)-34*a^(2:ℕ)*r-6*a^(2:ℕ)-4*r)/(a^(3:ℕ))*z 3*z 6)))) +
      ((((-2*a^(4:ℕ)+2*a^(2:ℕ)*r-10*a^(2:ℕ)-2*r)/(a^(2:ℕ))*z 3*z 7 +
      ((-6*a^(4:ℕ)-18*a^(2:ℕ)*r-10*a^(2:ℕ)-6*r)/(a^(3:ℕ))*z 3*z 10 +
      14*z 3*z 11)) +
      (8*z 3*z 12 +
      ((6-4*r)/(a)*z 3*z 14 +
      (4*a^(2:ℕ)*r-12*a^(2:ℕ))/(r)*z 4*z 4))) +
      ((44*z 4*z 6 +
      ((-6*a*r-2*a)/(r)*z 4*z 7 +
      16*z 4*z 10)) +
      (((14*a*r-2*a)/(r)*z 4*z 11 +
      12*a*z 4*z 12) +
      (2*z 4*z 15 +
      (9*a^(2:ℕ)+9*r)/(2*a^(2:ℕ))*z 4*z 16))))) +
      (((((-2*a^(2:ℕ)-2)*z 5*z 5 +
      ((4*a^(2:ℕ)+4)/(a)*z 5*z 8 +
      (-4*a^(2:ℕ)-4)/(a)*z 5*z 9)) +
      ((r)/(a)*z 5*z 13 +
      ((-34*r)/(a^(2:ℕ))*z 6*z 6 +
      (-2*a^(4:ℕ)+2*a^(2:ℕ)*r+2*a^(2:ℕ)-2*r)/(a^(3:ℕ))*z 6*z 7))) +
      (((a^(4:ℕ)-23*a^(2:ℕ)*r+a^(2:ℕ)+r)/(a^(4:ℕ))*z 6*z 10 +
      ((3*a^(4:ℕ)-3*a^(2:ℕ)*r+7*a^(2:ℕ)+3*r)/(a^(3:ℕ))*z 6*z 11 +
      (2*a^(4:ℕ)-2*a^(2:ℕ)*r+2*a^(2:ℕ)+2*r)/(a^(3:ℕ))*z 6*z 12)) +
      (((-a^(4:ℕ)-3*a^(2:ℕ)*r-a^(2:ℕ)-r)/(a^(4:ℕ))*z 6*z 14 +
      (a^(4:ℕ)-a^(2:ℕ)*r+a^(2:ℕ)+r)/(a^(4:ℕ))*z 6*z 15) +
      ((a^(6:ℕ)+2*a^(4:ℕ)-a^(2:ℕ)*r^(2:ℕ)+3*a^(2:ℕ)*r+r^(2:ℕ))/(2*a^(6:ℕ))*z 6*z 16 +
      2*z 7*z 7)))) +
      ((((-2*a^(4:ℕ)+2*a^(2:ℕ)*r-2*r)/(a^(3:ℕ))*z 7*z 10 +
      (-6*z 7*z 11 +
      -2*z 7*z 12)) +
      (((-4)/(a)*z 7*z 14 +
      (2*a^(2:ℕ)+2)/(a^(2:ℕ))*z 8*z 8) +
      ((-4*a^(2:ℕ)-4)/(a^(2:ℕ))*z 8*z 9 +
      (r-1)/(a^(2:ℕ))*z 8*z 13))) +
      (((-a^(4:ℕ)-a^(2:ℕ)*r-a^(2:ℕ)-r)/(a^(4:ℕ))*z 9*z 13 +
      ((-2*a^(4:ℕ)-6*a^(2:ℕ)*r-2*a^(2:ℕ)-2*r)/(a^(4:ℕ))*z 10*z 10 +
      (2-4*r)/(a^(2:ℕ))*z 10*z 14)) +
      ((4*z 11*z 11 +
      6*z 11*z 12) +
      (8*z 12*z 12 +
      (-a^(6:ℕ)+3*a^(4:ℕ)*r+4*a^(2:ℕ)*r^(2:ℕ)-a^(2:ℕ)*r-r^(2:ℕ))/(2*a^(6:ℕ))*z 13*z 13))))))

theorem readH37 (z : V) :
    quad a z (condition s u 37) =
      H37 a r z := by
  dsimp only [condition,Jet.residual]
  simp only [map_add,map_smul,smul_eq_mul,readB0_12 c hr,readB0_16 c hr,readB2_14 c hr,readCq1_3 c hr]
  simp only [B0_12,B0_16,B2_14,H37,Cq1_3]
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
