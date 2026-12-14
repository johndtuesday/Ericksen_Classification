import AppendixJ.ExactPolar
import AppendixJ.ExactSpeed0
import AppendixJ.NormalForcing
import AppendixJ.ExactForce11
import AppendixJ.ExactLinear11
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

def B0_11 (a r : ℂ) (z : V) : ℂ :=
      ((((((-6*a^(4:ℕ)-6*a^(2:ℕ)*r-6*a^(2:ℕ)-6*r)/(a^(2:ℕ))*z 0*z 5 +
      (-12*a^(4:ℕ)-12*a^(2:ℕ)*r-12*a^(2:ℕ)-12*r)/(a^(3:ℕ))*z 0*z 8) +
      ((-2*a^(6:ℕ)-4*a^(4:ℕ)*r-2*a^(4:ℕ)-2*a^(2:ℕ)*r^(2:ℕ)-4*a^(2:ℕ)*r-2*r^(2:ℕ))/(a^(5:ℕ))*z 0*z 13 +
      ((-8*a^(4:ℕ)-8*a^(2:ℕ)*r-8*a^(2:ℕ)-8*r)/(a^(2:ℕ))*z 1*z 8 +
      (-12*a^(2:ℕ)-12*r)/(a^(2:ℕ))*z 1*z 13))) +
      (((-a^(2:ℕ)-1)/(2*a)*z 2*z 2 +
      ((-2*a^(4:ℕ)-2*a^(2:ℕ)*r-2*a^(2:ℕ)-2*r)/(a^(2:ℕ))*z 2*z 3 +
      (a^(4:ℕ)+a^(2:ℕ)*r+a^(2:ℕ)+r)/(a^(3:ℕ))*z 2*z 6)) +
      ((-2*a^(4:ℕ)-2*a^(2:ℕ)*r-2*a^(2:ℕ)-2*r)/(a^(2:ℕ))*z 2*z 7 +
      ((-2*a^(4:ℕ)-2*a^(2:ℕ)*r-2*a^(2:ℕ)-2*r)/(a^(3:ℕ))*z 2*z 10 +
      -8*z 2*z 12)))) +
      ((((-4)/(a)*z 2*z 14 +
      ((-24*a^(2:ℕ)-24*r)/(a)*z 3*z 3 +
      (18*a^(2:ℕ)+18*r)*z 3*z 4)) +
      ((-2*a^(2:ℕ)*r-26*a^(2:ℕ)-2*r^(2:ℕ)-26*r)/(a^(2:ℕ))*z 3*z 6 +
      ((-8*a^(2:ℕ)-8*r)/(a)*z 3*z 7 +
      (-28*a^(2:ℕ)-28*r)/(a^(2:ℕ))*z 3*z 10))) +
      (((-16*a^(2:ℕ)-16*r)/(a)*z 3*z 11 +
      ((-26*a^(2:ℕ)-26*r)/(a)*z 3*z 12 +
      (6*a^(2:ℕ)+6*r)/(a^(2:ℕ))*z 3*z 14)) +
      ((-8*a^(2:ℕ)-8*r)/(a^(2:ℕ))*z 3*z 15 +
      ((-5*a^(4:ℕ)-10*a^(2:ℕ)*r-5*r^(2:ℕ))/(a^(4:ℕ))*z 3*z 16 +
      (-19*a^(3:ℕ)-19*a*r)/(2*r)*z 4*z 4))))) +
      (((((23*a^(2:ℕ)+23*r)/(a)*z 4*z 6 +
      ((-10*a^(2:ℕ)-10*r)/(r)*z 4*z 7 +
      (10*a^(2:ℕ)+10*r)/(a)*z 4*z 10)) +
      ((-10*a^(2:ℕ)-10*r)/(r)*z 4*z 11 +
      ((-2*a^(2:ℕ)-2*r)/(a)*z 4*z 14 +
      (-10*a^(4:ℕ)-10*a^(2:ℕ)*r-10*a^(2:ℕ)-10*r)/(a^(2:ℕ))*z 5*z 8))) +
      (((-2*a^(2:ℕ)-2*r)/(a^(2:ℕ))*z 5*z 13 +
      ((-a^(6:ℕ)-a^(4:ℕ)*r-a^(4:ℕ)-2*a^(2:ℕ)*r-r^(2:ℕ))/(2*a^(5:ℕ))*z 6*z 6 +
      (-8*a^(2:ℕ)-8*r)/(a^(2:ℕ))*z 6*z 7)) +
      ((2*a^(6:ℕ)+2*a^(4:ℕ)*r+2*a^(4:ℕ)+4*a^(2:ℕ)*r+2*r^(2:ℕ))/(a^(5:ℕ))*z 6*z 10 +
      ((-2*a^(2:ℕ)-2*r)/(a^(2:ℕ))*z 6*z 11 +
      (-10*a^(2:ℕ)-10*r)/(a^(2:ℕ))*z 6*z 12)))) +
      ((((-4*a^(2:ℕ)-4*r)/(a^(2:ℕ))*z 7*z 10 +
      ((-12*a^(2:ℕ)-12*r)/(a)*z 7*z 11 +
      (-8*a^(2:ℕ)-8*r)/(a)*z 7*z 12)) +
      ((4*a^(2:ℕ)+4*r)/(a^(2:ℕ))*z 7*z 14 +
      ((-4*a^(2:ℕ)-4*r)/(a^(2:ℕ))*z 7*z 15 +
      (-2*a^(4:ℕ)-4*a^(2:ℕ)*r-2*r^(2:ℕ))/(a^(4:ℕ))*z 7*z 16))) +
      (((2*a^(4:ℕ)+2*a^(2:ℕ)*r+2*a^(2:ℕ)+2*r)/(a^(3:ℕ))*z 8*z 8 +
      ((-4*a^(4:ℕ)-4*a^(2:ℕ)*r-4*a^(2:ℕ)-4*r)/(a^(3:ℕ))*z 8*z 9 +
      (-4*a^(6:ℕ)-8*a^(4:ℕ)*r-4*a^(4:ℕ)-4*a^(2:ℕ)*r^(2:ℕ)-8*a^(2:ℕ)*r-4*r^(2:ℕ))/(a^(5:ℕ))*z 8*z 13)) +
      ((-16*a^(2:ℕ)-16*r)/(a^(2:ℕ))*z 10*z 12 +
      ((-2*a^(2:ℕ)-2*r)/(a^(2:ℕ))*z 11*z 14 +
      (-2*a^(2:ℕ)-2*r)/(a^(2:ℕ))*z 12*z 14))))))

theorem readB0_11 (z : V) :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 0 11) =
      B0_11 a r z := by
  have f := Normal.forcing c.spec a
  rw [as_derivative,radial_second _ _ (along f _) (grade_r _ _),shift_eq c.spec]
  simp only [readR11 c hr,R11,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readL11 c hr]
  simp only [L11,
    show (X (8 : Fin 17) : P) = bx 8 by rfl,
    show (X (13 : Fin 17) : P) = qx 4 by rfl,dir_b,dir_q,dir_t]
  simp only [readY0_8 c hr,
    readE0_4 c hr,
    readS0_0 c hr,readS0_1 c hr,readS0_2 c hr,readS0_3 c hr,readS0_4 c hr,readS0_6 c hr,readS0_7 c hr,readS0_8 c hr,readS0_10 c hr,readS0_11 c hr,readS0_12 c hr,readS0_13 c hr,readS0_14 c hr]
  simp [B0_11,rate,
    Y0_8,
    E0_4,
    S0_0,S0_1,S0_2,S0_3,S0_4,S0_6,S0_7,S0_8,S0_10,S0_11,S0_12,S0_13,S0_14]
  have good : Regular a r := regular c hr
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

end
end Ericksen.AppendixJ.Exact
