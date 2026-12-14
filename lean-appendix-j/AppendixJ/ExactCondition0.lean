import AppendixJ.ExactTop0_2
import AppendixJ.ExactTop0_4
import AppendixJ.ExactTop0_6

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

def H0 (a r : ℂ) (z : V) : ℂ :=
      (((((-36*a*z 0*z 3 +
      (8*a^(2:ℕ))/(r)*z 0*z 4) +
      (-44*z 0*z 6 +
      -16*z 0*z 10)) +
      ((-24*a*z 0*z 11 +
      -16*a*z 0*z 12) +
      (4*z 0*z 14 +
      -4*z 0*z 15))) +
      ((((-2*a^(2:ℕ)-2*r)/(a^(2:ℕ))*z 0*z 16 +
      -28*a^(2:ℕ)*z 1*z 3) +
      (-52*a*z 1*z 6 +
      (-24*a^(2:ℕ))/(r)*z 1*z 7)) +
      ((-16*a*z 1*z 10 +
      (-16*a^(2:ℕ))/(r)*z 1*z 11) +
      (4*a*z 1*z 14 +
      (-2*z 2*z 13 +
      -24*a^(2:ℕ)*z 3*z 5))))) +
      ((((12*a*z 3*z 8 +
      -20*a*z 3*z 9) +
      ((-12*a^(2:ℕ)-12*r)/(a)*z 3*z 13 +
      (-4*a^(3:ℕ))/(r)*z 4*z 5)) +
      (((-4*a^(2:ℕ)*r-4*a^(2:ℕ))/(r)*z 4*z 8 +
      (16*a^(2:ℕ))/(r)*z 4*z 9) +
      ((2*a^(2:ℕ)+2*r)/(r)*z 4*z 13 +
      (-24*a*z 5*z 6 +
      -12*a*z 5*z 10)))) +
      ((((-8*a^(2:ℕ))/(r)*z 5*z 11 +
      -4*a*z 5*z 14) +
      ((-4*a^(4:ℕ)-4*a^(2:ℕ)*r+12*a^(2:ℕ)-4*r)/(a^(2:ℕ))*z 6*z 8 +
      -36*z 6*z 9)) +
      (((-10*a^(2:ℕ)-10*r)/(a^(2:ℕ))*z 6*z 13 +
      4*z 8*z 10) +
      (-8*a*z 8*z 12 +
      (-12*z 9*z 10 +
      (-2*a^(2:ℕ)-2*r)/(a^(2:ℕ))*z 10*z 13))))))

theorem readH0 (z : V) :
    quad a z (condition s u 0) =
      H0 a r z := by
  dsimp only [condition,Jet.residual]
  simp only [map_add,map_smul,smul_eq_mul,readB0_2 c hr,readB0_4 c hr,readB0_6 c hr]
  simp only [B0_2,B0_4,B0_6,H0]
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
