import AppendixJ.ExactPolar
import AppendixJ.ExactSpeed0
import AppendixJ.NormalForcing
import AppendixJ.ExactForce9
import AppendixJ.ExactLinear9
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

def B0_9 (a r : ℂ) (z : V) : ℂ :=
      ((((((-6*r-15)*z 0*z 3 +
      13*a*z 0*z 4) +
      ((-4*r)/(a)*z 0*z 6 +
      ((-4*r)/(a)*z 0*z 10 +
      -14*z 0*z 11))) +
      ((-5*z 0*z 12 +
      ((-2)/(a)*z 0*z 14 +
      -22*a*z 1*z 3)) +
      (6*a^(2:ℕ)*z 1*z 4 +
      (-2*r*z 1*z 6 +
      -12*z 1*z 10)))) +
      (((-14*a*z 1*z 11 +
      -5*a*z 1*z 12) +
      (6*z 1*z 14 +
      (-2*z 1*z 15 +
      (-a^(2:ℕ)-r)/(2*a^(2:ℕ))*z 1*z 16))) +
      (((-a^(2:ℕ)-1)*z 2*z 5 +
      ((1-3*r)/(2*a)*z 2*z 13 +
      -6*a*z 3*z 5)) +
      ((5-2*r)*z 3*z 8 +
      (-8*z 3*z 9 +
      (-13*a^(2:ℕ)-13*r)/(2*a^(2:ℕ))*z 3*z 13))))) +
      ((((2*a^(2:ℕ)*z 4*z 5 +
      -a*z 4*z 8) +
      (-a*z 4*z 9 +
      ((-3*a^(2:ℕ)-3*r)/(2*a)*z 4*z 13 +
      (-a^(4:ℕ)-a^(2:ℕ)*r-a^(2:ℕ)-r)/(a^(2:ℕ))*z 5*z 6))) +
      ((-7*z 5*z 10 +
      (-8*a*z 5*z 11 +
      -9*a*z 5*z 12)) +
      (2*z 5*z 14 +
      (-2*z 5*z 15 +
      (-3*a^(2:ℕ)-3*r)/(2*a^(2:ℕ))*z 5*z 16)))) +
      ((((-4*a^(4:ℕ)-4*a^(2:ℕ)*r-4*a^(2:ℕ)-4*r)/(a^(3:ℕ))*z 6*z 8 +
      (-a^(6:ℕ)-2*a^(4:ℕ)*r-2*a^(4:ℕ)-a^(2:ℕ)*r^(2:ℕ)-3*a^(2:ℕ)*r-r^(2:ℕ))/(2*a^(5:ℕ))*z 6*z 13) +
      (-2*z 7*z 8 +
      ((-3)/(a)*z 8*z 10 +
      7*z 8*z 11))) +
      ((z 8*z 12 +
      ((-2)/(a)*z 8*z 14 +
      -3*z 9*z 11)) +
      (-2*z 9*z 12 +
      ((-2*a^(2:ℕ)-2*r)/(a^(2:ℕ))*z 11*z 13 +
      (-5*a^(2:ℕ)-5*r)/(2*a^(2:ℕ))*z 12*z 13))))))

theorem readB0_9 (z : V) :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 0 9) =
      B0_9 a r z := by
  have f := Normal.forcing c.spec a
  rw [as_derivative,radial_second _ _ (along f _) (grade_r _ _),shift_eq c.spec]
  simp only [readR9 c hr,R9,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readL9 c hr]
  simp only [L9,
    show (X (3 : Fin 17) : P) = bx 3 by rfl,
    show (X (4 : Fin 17) : P) = bx 4 by rfl,
    show (X (10 : Fin 17) : P) = qx 1 by rfl,
    show (X (11 : Fin 17) : P) = qx 2 by rfl,
    show (X (12 : Fin 17) : P) = qx 3 by rfl,
    show (X (14 : Fin 17) : P) = qx 5 by rfl,dir_b,dir_q,dir_t]
  simp only [readY0_3 c hr,readY0_4 c hr,
    readE0_1 c hr,readE0_2 c hr,readE0_3 c hr,readE0_5 c hr,
    readS0_0 c hr,readS0_1 c hr,readS0_3 c hr,readS0_4 c hr,readS0_5 c hr,readS0_6 c hr,readS0_8 c hr,readS0_9 c hr,readS0_10 c hr,readS0_11 c hr,readS0_12 c hr,readS0_13 c hr,readS0_14 c hr]
  simp [B0_9,rate,
    Y0_3,Y0_4,
    E0_1,E0_2,E0_3,E0_5,
    S0_0,S0_1,S0_3,S0_4,S0_5,S0_6,S0_8,S0_9,S0_10,S0_11,S0_12,S0_13,S0_14]
  have good : Regular a r := regular c hr
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

end
end Ericksen.AppendixJ.Exact
