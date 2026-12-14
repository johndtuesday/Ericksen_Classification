import AppendixJ.ExactPolar
import AppendixJ.ExactSpeed0
import AppendixJ.NormalForcing
import AppendixJ.ExactForce3
import AppendixJ.ExactLinear3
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

def B0_3 (a r : ℂ) (z : V) : ℂ :=
      ((((((-6*r-15)*z 0*z 3 +
      14*a*z 0*z 4) +
      ((-4*r)/(a)*z 0*z 6 +
      (z 0*z 7 +
      (-4*r)/(a)*z 0*z 10))) +
      ((-14*z 0*z 11 +
      (-6*z 0*z 12 +
      (-2)/(a)*z 0*z 14)) +
      (-21*a*z 1*z 3 +
      (6*a^(2:ℕ)*z 1*z 4 +
      (12-2*r)*z 1*z 6)))) +
      (((-a*z 1*z 7 +
      (-12*z 1*z 10 +
      -14*a*z 1*z 11)) +
      (-6*a*z 1*z 12 +
      (4*z 1*z 14 +
      -2*z 1*z 15))) +
      (((-a^(2:ℕ)-r)/(a^(2:ℕ))*z 1*z 16 +
      ((-a^(2:ℕ)-1)*z 2*z 5 +
      (-a^(2:ℕ)-1)/(a)*z 2*z 8)) +
      ((-a^(4:ℕ)-4*a^(2:ℕ)*r-r)/(2*a^(3:ℕ))*z 2*z 13 +
      (-7*a*z 3*z 5 +
      (-2*a^(4:ℕ)-4*a^(2:ℕ)*r+4*a^(2:ℕ)-2*r)/(a^(2:ℕ))*z 3*z 8))))) +
      ((((-9*z 3*z 9 +
      ((-11*a^(2:ℕ)-11*r)/(2*a^(2:ℕ))*z 3*z 13 +
      3*a^(2:ℕ)*z 4*z 5)) +
      (-a*z 4*z 8 +
      (-2*a*z 4*z 9 +
      (-a^(2:ℕ)-r)/(a)*z 4*z 13))) +
      ((3*z 5*z 6 +
      (-2*a*z 5*z 7 +
      -8*z 5*z 10)) +
      (-8*a*z 5*z 11 +
      (-6*a*z 5*z 12 +
      -2*z 5*z 15)))) +
      ((((-a^(2:ℕ)-r)/(a^(2:ℕ))*z 5*z 16 +
      ((-4*a^(4:ℕ)-4*a^(2:ℕ)*r-a^(2:ℕ)-4*r)/(a^(3:ℕ))*z 6*z 8 +
      -3*z 7*z 8)) +
      (3*z 7*z 9 +
      ((a^(2:ℕ)+r)/(2*a^(2:ℕ))*z 7*z 13 +
      (-2*a^(4:ℕ)-2*a^(2:ℕ)*r-5*a^(2:ℕ)-2*r)/(a^(3:ℕ))*z 8*z 10))) +
      ((8*z 8*z 11 +
      ((1)/(a)*z 8*z 14 +
      -4*z 9*z 11)) +
      (-2*z 9*z 12 +
      ((-3*a^(2:ℕ)-3*r)/(2*a^(2:ℕ))*z 11*z 13 +
      (-a^(2:ℕ)-r)/(2*a^(2:ℕ))*z 12*z 13))))))

theorem readB0_3 (z : V) :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 0 3) =
      B0_3 a r z := by
  have f := Normal.forcing c.spec a
  rw [as_derivative,radial_second _ _ (along f _) (grade_r _ _),shift_eq c.spec]
  simp only [readR3 c hr,R3,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readL3 c hr]
  simp only [L3,
    show (X (3 : Fin 17) : P) = bx 3 by rfl,
    show (X (4 : Fin 17) : P) = bx 4 by rfl,
    show (X (6 : Fin 17) : P) = bx 6 by rfl,
    show (X (7 : Fin 17) : P) = bx 7 by rfl,
    show (X (10 : Fin 17) : P) = qx 1 by rfl,
    show (X (11 : Fin 17) : P) = qx 2 by rfl,
    show (X (12 : Fin 17) : P) = qx 3 by rfl,dir_b,dir_q,dir_t]
  simp only [readY0_3 c hr,readY0_4 c hr,readY0_6 c hr,readY0_7 c hr,
    readE0_1 c hr,readE0_2 c hr,readE0_3 c hr,
    readS0_0 c hr,readS0_1 c hr,readS0_2 c hr,readS0_3 c hr,readS0_4 c hr,readS0_5 c hr,readS0_6 c hr,readS0_7 c hr,readS0_8 c hr,readS0_9 c hr,readS0_10 c hr,readS0_11 c hr,readS0_12 c hr,readS0_13 c hr]
  simp [B0_3,rate,
    Y0_3,Y0_4,Y0_6,Y0_7,
    E0_1,E0_2,E0_3,
    S0_0,S0_1,S0_2,S0_3,S0_4,S0_5,S0_6,S0_7,S0_8,S0_9,S0_10,S0_11,S0_12,S0_13]
  have good : Regular a r := regular c hr
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

end
end Ericksen.AppendixJ.Exact
