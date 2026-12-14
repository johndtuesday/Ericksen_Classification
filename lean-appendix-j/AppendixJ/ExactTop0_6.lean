import AppendixJ.ExactPolar
import AppendixJ.ExactSpeed0
import AppendixJ.NormalForcing
import AppendixJ.ExactForce6
import AppendixJ.ExactLinear6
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

def B0_6 (a r : ℂ) (z : V) : ℂ :=
      (((((-40*a*z 0*z 3 +
      (4*a^(2:ℕ))/(r)*z 0*z 4) +
      (-44*z 0*z 6 +
      (-16*z 0*z 10 +
      -24*a*z 0*z 11))) +
      ((-16*a*z 0*z 12 +
      4*z 0*z 14) +
      (-4*z 0*z 15 +
      ((-2*a^(2:ℕ)-2*r)/(a^(2:ℕ))*z 0*z 16 +
      (-28*a^(2:ℕ)*r-30*a^(2:ℕ))/(r)*z 1*z 3)))) +
      ((((6*a^(3:ℕ))/(r)*z 1*z 4 +
      -56*a*z 1*z 6) +
      ((-24*a^(2:ℕ))/(r)*z 1*z 7 +
      (-16*a*z 1*z 10 +
      (-44*a^(2:ℕ))/(r)*z 1*z 11))) +
      (((-4*a^(2:ℕ))/(r)*z 1*z 12 +
      4*a*z 1*z 14) +
      (-6*z 2*z 13 +
      ((-24*a^(2:ℕ)*r+2*a^(2:ℕ))/(r)*z 3*z 5 +
      (8*a*r+4*a)/(r)*z 3*z 8))))) +
      ((((-16*a*z 3*z 9 +
      (-16*a^(2:ℕ)-16*r)/(a)*z 3*z 13) +
      ((-4*a^(2:ℕ)*r-2*a^(2:ℕ))/(r)*z 4*z 8 +
      ((2*a^(2:ℕ))/(r)*z 4*z 9 +
      (8*a^(2:ℕ)+8*r)/(r)*z 4*z 13))) +
      ((-24*a*z 5*z 6 +
      (-2*a^(2:ℕ))/(r)*z 5*z 7) +
      (-12*a*z 5*z 10 +
      ((-14*a^(2:ℕ))/(r)*z 5*z 11 +
      (2*a^(2:ℕ))/(r)*z 5*z 12)))) +
      (((-4*a*z 5*z 14 +
      (-4*a^(4:ℕ)-4*a^(2:ℕ)*r+12*a^(2:ℕ)-4*r)/(a^(2:ℕ))*z 6*z 8) +
      (-32*z 6*z 9 +
      ((-14*a^(2:ℕ)-14*r)/(a^(2:ℕ))*z 6*z 13 +
      (-6*a)/(r)*z 7*z 8))) +
      (((-a^(2:ℕ)-r)/(a*r)*z 7*z 13 +
      4*z 8*z 10) +
      (-8*a*z 8*z 12 +
      (-8*z 9*z 10 +
      (-6*a^(2:ℕ)-6*r)/(a^(2:ℕ))*z 10*z 13))))))

theorem readB0_6 (z : V) :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 0 6) =
      B0_6 a r z := by
  have f := Normal.forcing c.spec a
  rw [as_derivative,radial_second _ _ (along f _) (grade_r _ _),shift_eq c.spec]
  simp only [readR6 c hr,R6,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readL6 c hr]
  simp only [L6,
    show (X (3 : Fin 17) : P) = bx 3 by rfl,
    show (X (4 : Fin 17) : P) = bx 4 by rfl,
    show (X (6 : Fin 17) : P) = bx 6 by rfl,
    show (X (7 : Fin 17) : P) = bx 7 by rfl,
    show (X (10 : Fin 17) : P) = qx 1 by rfl,
    show (X (11 : Fin 17) : P) = qx 2 by rfl,dir_b,dir_q,dir_t]
  simp only [readY0_3 c hr,readY0_4 c hr,readY0_6 c hr,readY0_7 c hr,
    readE0_1 c hr,readE0_2 c hr,
    readS0_0 c hr,readS0_1 c hr,readS0_2 c hr,readS0_3 c hr,readS0_4 c hr,readS0_5 c hr,readS0_6 c hr,readS0_7 c hr,readS0_8 c hr,readS0_9 c hr,readS0_10 c hr,readS0_11 c hr,readS0_13 c hr]
  simp [B0_6,rate,
    Y0_3,Y0_4,Y0_6,Y0_7,
    E0_1,E0_2,
    S0_0,S0_1,S0_2,S0_3,S0_4,S0_5,S0_6,S0_7,S0_8,S0_9,S0_10,S0_11,S0_13]
  have good : Regular a r := regular c hr
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

end
end Ericksen.AppendixJ.Exact
