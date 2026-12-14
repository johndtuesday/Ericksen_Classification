import AppendixJ.ExactPolar
import AppendixJ.ExactSpeed0
import AppendixJ.NormalForcing
import AppendixJ.ExactForce12
import AppendixJ.ExactLinear12
import AppendixJ.ExactBrackets0
import AppendixJ.ExactRestore0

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

def B0_12 (a r : ℂ) (z : V) : ℂ :=
      ((((((7*a^(2:ℕ)+7)/(a)*z 0*z 5 +
      ((7*a^(2:ℕ)+7)/(a^(2:ℕ))*z 0*z 8 +
      (5*a^(4:ℕ)-3*a^(2:ℕ)*r+5*a^(2:ℕ)+5*r)/(2*a^(4:ℕ))*z 0*z 13)) +
      ((5*a^(2:ℕ)+5)*z 1*z 5 +
      ((4*a^(2:ℕ)+4)/(a)*z 1*z 8 +
      (5*a^(4:ℕ)-3*a^(2:ℕ)*r+5*a^(2:ℕ)+5*r)/(2*a^(3:ℕ))*z 1*z 13))) +
      (((-a^(2:ℕ)*r-r)/(4*(a^(2:ℕ)+r))*z 2*z 2 +
      ((a^(2:ℕ)+1)/(a)*z 2*z 3 +
      (-a^(2:ℕ)-1)/(2)*z 2*z 4)) +
      (((a^(2:ℕ)+1)/(a)*z 2*z 7 +
      (a^(2:ℕ)+1)/(a^(2:ℕ))*z 2*z 10) +
      ((2*a^(2:ℕ)+2)/(a)*z 2*z 11 +
      (4*a^(4:ℕ)+4*a^(2:ℕ)+4*r)/(a*(a^(2:ℕ)+r))*z 2*z 12)))) +
      ((((-a^(2:ℕ)-1)/(a^(2:ℕ))*z 2*z 14 +
      ((a^(2:ℕ)+1)/(a^(2:ℕ))*z 2*z 15 +
      (a^(4:ℕ)+a^(2:ℕ)*r+a^(2:ℕ)+r)/(2*a^(4:ℕ))*z 2*z 16)) +
      (((4*a^(4:ℕ)+12*a^(2:ℕ)*r-6*a^(2:ℕ)+4*r)/(a^(2:ℕ))*z 3*z 3 +
      -39*a*z 3*z 4) +
      ((3*a^(4:ℕ)+21*a^(2:ℕ)*r+3*a^(2:ℕ)+3*r)/(a^(3:ℕ))*z 3*z 6 +
      (2*a^(4:ℕ)+2*a^(2:ℕ)+2*r)/(a^(2:ℕ))*z 3*z 7))) +
      (((6*a^(4:ℕ)+24*a^(2:ℕ)*r+6*a^(2:ℕ)+6*r)/(a^(3:ℕ))*z 3*z 10 +
      (-16*z 3*z 11 +
      -9*z 3*z 12)) +
      (((-5)/(a)*z 3*z 14 +
      (-a^(4:ℕ)-a^(2:ℕ)*r+44*a^(2:ℕ)-r)/(4*r)*z 4*z 4) +
      ((-73)/(2)*z 4*z 6 +
      (a^(4:ℕ)+2*a^(2:ℕ)*r+a^(2:ℕ)+r)/(a*r)*z 4*z 7))))) +
      ((((-29*z 4*z 10 +
      ((a^(4:ℕ)-22*a^(2:ℕ)*r+a^(2:ℕ)+r)/(a*r)*z 4*z 11 +
      -16*a*z 4*z 12)) +
      ((5*z 4*z 14 +
      -5*z 4*z 15) +
      ((-5*a^(2:ℕ)-5*r)/(2*a^(2:ℕ))*z 4*z 16 +
      (2*a^(2:ℕ)+2)*z 5*z 5))) +
      (((-4*a^(2:ℕ)-4)/(a)*z 5*z 8 +
      ((3*a^(2:ℕ)+3)/(a)*z 5*z 9 +
      (2*a^(4:ℕ)+2*a^(2:ℕ)+2*r)/(a^(3:ℕ))*z 5*z 13)) +
      (((49*r)/(4*a^(2:ℕ))*z 6*z 6 +
      (2*a^(4:ℕ)+2*a^(2:ℕ)+2*r)/(a^(3:ℕ))*z 6*z 7) +
      ((-a^(4:ℕ)+24*a^(2:ℕ)*r-a^(2:ℕ)-r)/(a^(4:ℕ))*z 6*z 10 +
      (-3*a^(4:ℕ)-3*a^(2:ℕ)-3*r)/(a^(3:ℕ))*z 6*z 11)))) +
      ((((-2*a^(4:ℕ)-2*a^(2:ℕ)-2*r)/(a^(3:ℕ))*z 6*z 12 +
      ((a^(4:ℕ)+a^(2:ℕ)+r)/(a^(4:ℕ))*z 6*z 14 +
      (-a^(4:ℕ)-a^(2:ℕ)-r)/(a^(4:ℕ))*z 6*z 15)) +
      (((-a^(6:ℕ)-a^(4:ℕ)*r-a^(4:ℕ)-2*a^(2:ℕ)*r-r^(2:ℕ))/(2*a^(6:ℕ))*z 6*z 16 +
      (2*a^(4:ℕ)+2*a^(2:ℕ)+2*r)/(a^(3:ℕ))*z 7*z 10) +
      ((-3*a^(2:ℕ)-3)/(a^(2:ℕ))*z 8*z 8 +
      (4*a^(2:ℕ)+4)/(a^(2:ℕ))*z 8*z 9))) +
      (((r)/(a^(2:ℕ))*z 8*z 13 +
      ((a^(4:ℕ)+a^(2:ℕ)+r)/(a^(4:ℕ))*z 9*z 13 +
      (2*a^(4:ℕ)+12*a^(2:ℕ)*r+2*a^(2:ℕ)+2*r)/(a^(4:ℕ))*z 10*z 10)) +
      ((-4*z 11*z 11 +
      -9*z 11*z 12) +
      (-5*z 12*z 12 +
      (a^(6:ℕ)+a^(4:ℕ)*r+a^(4:ℕ)+2*a^(2:ℕ)*r+r^(2:ℕ))/(2*a^(6:ℕ))*z 13*z 13))))))

theorem readB0_12 (z : V) :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 0 12) =
      B0_12 a r z := by
  have f := Normal.forcing c.spec a
  rw [as_derivative,radial_second _ _ (along f _) (grade_r _ _),shift_eq c.spec]
  simp only [readR12 c hr,R12,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readL12 c hr]
  simp only [L12,
    show (X (5 : Fin 17) : P) = bx 5 by rfl,
    show (X (13 : Fin 17) : P) = qx 4 by rfl,dir_b,dir_q,dir_t]
  simp only [readY0_5 c hr,
    readE0_4 c hr,
    readS0_0 c hr,readS0_1 c hr,readS0_2 c hr,readS0_3 c hr,readS0_4 c hr,readS0_5 c hr,readS0_6 c hr,readS0_7 c hr,readS0_8 c hr,readS0_9 c hr,readS0_10 c hr,readS0_11 c hr,readS0_12 c hr,readS0_13 c hr]
  simp [B0_12,rate,
    Y0_5,
    E0_4,
    S0_0,S0_1,S0_2,S0_3,S0_4,S0_5,S0_6,S0_7,S0_8,S0_9,S0_10,S0_11,S0_12,S0_13]
  have good : Regular a r := regular c hr
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

end
end Ericksen.AppendixJ.Exact
