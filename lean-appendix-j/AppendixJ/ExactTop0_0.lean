import AppendixJ.ExactPolar
import AppendixJ.ExactSpeed0
import AppendixJ.NormalForcing
import AppendixJ.ExactForce0
import AppendixJ.ExactLinear0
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

def B0_0 (a r : ℂ) (z : V) : ℂ :=
      (((((-20*z 0*z 0 +
      (-49*a*z 0*z 1 +
      -12*a*z 0*z 5)) +
      ((12*z 0*z 8 +
      -31*z 0*z 9) +
      ((-9*a^(2:ℕ)-9*r)/(a^(2:ℕ))*z 0*z 13 +
      -20*a^(2:ℕ)*z 1*z 1))) +
      (((-16*a^(2:ℕ)*z 1*z 5 +
      24*a*z 1*z 8) +
      (-31*a*z 1*z 9 +
      (-9*a^(2:ℕ)-9*r)/(a)*z 1*z 13)) +
      (((-20*a^(2:ℕ)*r+5*a^(2:ℕ))/(4*(a^(2:ℕ)+r))*z 2*z 2 +
      -12*a^(2:ℕ)*z 2*z 4) +
      ((-5)/(2)*z 2*z 6 +
      -12*a*z 2*z 7)))) +
      ((((-30*a*z 2*z 11 +
      -14*a*z 2*z 12) +
      (4*z 2*z 14 +
      -4*z 2*z 15)) +
      (((-2*a^(2:ℕ)-2*r)/(a^(2:ℕ))*z 2*z 16 +
      (-8*a^(4:ℕ)-12*a^(2:ℕ)*r-6*a^(2:ℕ)-8*r)/(a^(2:ℕ)+1)*z 3*z 3) +
      ((-4*a^(5:ℕ)+6*a^(3:ℕ)*r-4*a^(3:ℕ)-4*a*r)/(r*(a^(2:ℕ)+1))*z 3*z 4 +
      (-13*a^(4:ℕ)-25*a^(2:ℕ)*r-8*a^(2:ℕ)-13*r)/(a*(a^(2:ℕ)+1))*z 3*z 6))) +
      ((((-4*a^(4:ℕ)+2*a^(2:ℕ)*r^(2:ℕ)-4*a^(2:ℕ)*r-4*a^(2:ℕ)-4*r)/(r*(a^(2:ℕ)+1))*z 3*z 7 +
      (-16*a^(4:ℕ)-22*a^(2:ℕ)*r-11*a^(2:ℕ)-16*r)/(a*(a^(2:ℕ)+1))*z 3*z 10) +
      ((-4*a^(4:ℕ)-4*a^(2:ℕ)-4*r)/(r*(a^(2:ℕ)+1))*z 3*z 11 +
      (3*a^(2:ℕ))/(a^(2:ℕ)+1)*z 3*z 12)) +
      (((-5*a)/(a^(2:ℕ)+1)*z 3*z 14 +
      (-28*a^(6:ℕ)-20*a^(4:ℕ)*r-a^(4:ℕ)-28*a^(2:ℕ)*r)/(4*r*(a^(2:ℕ)+1))*z 4*z 4) +
      ((8*a^(4:ℕ)+8*a^(2:ℕ)*r+3*a^(2:ℕ)+8*r)/(2*(a^(2:ℕ)+1))*z 4*z 6 +
      (-11*a^(5:ℕ)-11*a^(3:ℕ)*r-6*a^(3:ℕ)-11*a*r)/(r*(a^(2:ℕ)+1))*z 4*z 7))))) +
      ((((((5*a^(2:ℕ))/(a^(2:ℕ)+1)*z 4*z 10 +
      (-13*a^(5:ℕ)-6*a^(3:ℕ)*r-8*a^(3:ℕ)-13*a*r)/(r*(a^(2:ℕ)+1))*z 4*z 11) +
      ((-2*a^(5:ℕ)+2*a^(3:ℕ)*r-2*a^(3:ℕ)-2*a*r)/(r*(a^(2:ℕ)+1))*z 4*z 12 +
      (-a^(2:ℕ))/(a^(2:ℕ)+1)*z 4*z 14)) +
      (((a^(2:ℕ))/(a^(2:ℕ)+1)*z 4*z 15 +
      (a^(2:ℕ)+r)/(2*(a^(2:ℕ)+1))*z 4*z 16) +
      (-10*a^(2:ℕ)*z 5*z 5 +
      12*a*z 5*z 8))) +
      (((-8*a*z 5*z 9 +
      (-17*a^(2:ℕ)-17*r)/(2*a)*z 5*z 13) +
      ((-15*a^(4:ℕ)-40*a^(2:ℕ)*r-15*a^(2:ℕ)-15*r)/(4*a^(2:ℕ)*(a^(2:ℕ)+1))*z 6*z 6 +
      (-3*a^(4:ℕ)-a^(2:ℕ)*r-13*a^(2:ℕ)-3*r)/(a*(a^(2:ℕ)+1))*z 6*z 7)) +
      (((-16*a^(4:ℕ)-25*a^(2:ℕ)*r-16*a^(2:ℕ)-16*r)/(a^(2:ℕ)*(a^(2:ℕ)+1))*z 6*z 10 +
      (4*a^(4:ℕ)+a^(2:ℕ)*r-a^(2:ℕ)+4*r)/(a*(a^(2:ℕ)+1))*z 6*z 11) +
      ((3*a^(4:ℕ)+a^(2:ℕ)*r+3*a^(2:ℕ)+3*r)/(a*(a^(2:ℕ)+1))*z 6*z 12 +
      (r)/(a^(2:ℕ)+1)*z 6*z 14)))) +
      (((((-r)/(a^(2:ℕ)+1)*z 6*z 15 +
      (-a^(2:ℕ)*r-r^(2:ℕ))/(2*a^(2:ℕ)*(a^(2:ℕ)+1))*z 6*z 16) +
      ((-5*a^(2:ℕ))/(a^(2:ℕ)+1)*z 7*z 7 +
      (2*a*r-5*a)/(a^(2:ℕ)+1)*z 7*z 10)) +
      (((-2*a^(2:ℕ)-2*r)/(r)*z 7*z 11 +
      (-2*a^(4:ℕ)-2*a^(2:ℕ)-2*r)/(r*(a^(2:ℕ)+1))*z 7*z 12) +
      ((-a)/(a^(2:ℕ)+1)*z 7*z 14 +
      -6*z 8*z 8))) +
      (((12*z 8*z 9 +
      (5*a^(2:ℕ)+5*r)/(a^(2:ℕ))*z 8*z 13) +
      (-5*z 9*z 9 +
      (-4*a^(2:ℕ)-4*r)/(a^(2:ℕ))*z 9*z 13)) +
      (((-8*a^(4:ℕ)-10*a^(2:ℕ)*r-8*a^(2:ℕ)-8*r)/(a^(2:ℕ)*(a^(2:ℕ)+1))*z 10*z 10 +
      (-2*a^(4:ℕ)-2*a^(2:ℕ)-2*r)/(r*(a^(2:ℕ)+1))*z 11*z 11) +
      ((-2*a^(4:ℕ)-2*a^(2:ℕ)-2*r)/(r*(a^(2:ℕ)+1))*z 11*z 12 +
      (-5*a^(4:ℕ)-10*a^(2:ℕ)*r-5*r^(2:ℕ))/(4*a^(4:ℕ))*z 13*z 13))))))

theorem readB0_0 (z : V) :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 0 0) =
      B0_0 a r z := by
  have f := Normal.forcing c.spec a
  rw [as_derivative,radial_second _ _ (along f _) (grade_r _ _),shift_eq c.spec]
  simp only [readR0 c hr,R0,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readL0 c hr]
  simp only [L0,
    show (X (0 : Fin 17) : P) = bx 0 by rfl,
    show (X (1 : Fin 17) : P) = bx 1 by rfl,
    show (X (5 : Fin 17) : P) = bx 5 by rfl,
    show (X (8 : Fin 17) : P) = bx 8 by rfl,
    show (X (9 : Fin 17) : P) = qx 0 by rfl,
    show (X (13 : Fin 17) : P) = qx 4 by rfl,dir_b,dir_q,dir_t]
  simp only [readY0_0 c hr,readY0_1 c hr,readY0_5 c hr,readY0_8 c hr,
    readE0_0 c hr,readE0_4 c hr,
    readS0_0 c hr,readS0_1 c hr,readS0_2 c hr,readS0_3 c hr,readS0_4 c hr,readS0_5 c hr,readS0_6 c hr,readS0_7 c hr,readS0_8 c hr,readS0_9 c hr,readS0_10 c hr,readS0_11 c hr,readS0_12 c hr,readS0_13 c hr]
  simp [B0_0,rate,
    Y0_0,Y0_1,Y0_5,Y0_8,
    E0_0,E0_4,
    S0_0,S0_1,S0_2,S0_3,S0_4,S0_5,S0_6,S0_7,S0_8,S0_9,S0_10,S0_11,S0_12,S0_13]
  have good : Regular a r := regular c hr
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

end
end Ericksen.AppendixJ.Exact
