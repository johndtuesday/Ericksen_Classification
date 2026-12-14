import AppendixJ.ExactPolar
import AppendixJ.ExactSpeed0
import AppendixJ.NormalForcing
import AppendixJ.ExactForce4
import AppendixJ.ExactLinear4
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

def B0_4 (a r : ℂ) (z : V) : ℂ :=
      ((((((44*r)/(a)*z 0*z 3 +
      (-18*r-8)*z 0*z 4) +
      ((22*r)/(a^(2:ℕ))*z 0*z 6 +
      ((12*r)/(a)*z 0*z 7 +
      (32*r)/(a^(2:ℕ))*z 0*z 10))) +
      (((36*r)/(a)*z 0*z 11 +
      ((24*r)/(a)*z 0*z 12 +
      (-8*r)/(a^(2:ℕ))*z 0*z 14)) +
      ((8*r)/(a^(2:ℕ))*z 0*z 15 +
      ((4*a^(2:ℕ)*r+4*r^(2:ℕ))/(a^(4:ℕ))*z 0*z 16 +
      34*r*z 1*z 3)))) +
      ((((22*r)/(a)*z 1*z 6 +
      (8*r+24)*z 1*z 7) +
      ((32*r)/(a)*z 1*z 10 +
      (16*z 1*z 11 +
      (-8*r)/(a)*z 1*z 14))) +
      ((24*r*z 3*z 5 +
      ((-22*r)/(a)*z 3*z 8 +
      (24*r)/(a)*z 3*z 9)) +
      ((16*a^(2:ℕ)*r+16*r^(2:ℕ))/(a^(3:ℕ))*z 3*z 13 +
      ((-2*a*r+4*a)*z 4*z 5 +
      (6*r+4)*z 4*z 8))))) +
      ((((-16*z 4*z 9 +
      (-2*a^(2:ℕ)-2*r)/(a^(2:ℕ))*z 4*z 13) +
      ((12*r)/(a)*z 5*z 6 +
      (8*r*z 5*z 7 +
      (22*r)/(a)*z 5*z 10))) +
      (((8-2*r)*z 5*z 11 +
      (-2*r*z 5*z 12 +
      (8*r)/(a)*z 5*z 14)) +
      ((8*a^(4:ℕ)*r+8*a^(2:ℕ)*r^(2:ℕ)+8*r^(2:ℕ))/(a^(4:ℕ))*z 6*z 8 +
      ((22*r)/(a^(2:ℕ))*z 6*z 9 +
      (-a^(2:ℕ)*r-r^(2:ℕ))/(a^(4:ℕ))*z 6*z 13)))) +
      ((((-2*r)/(a)*z 7*z 8 +
      (4*r)/(a)*z 7*z 9) +
      ((3*a^(2:ℕ)*r+3*r^(2:ℕ))/(a^(3:ℕ))*z 7*z 13 +
      ((-12*r)/(a^(2:ℕ))*z 8*z 10 +
      (-10*r)/(a)*z 8*z 11))) +
      (((10*r)/(a)*z 8*z 12 +
      ((2*r)/(a^(2:ℕ))*z 8*z 14 +
      (-2*r)/(a^(2:ℕ))*z 8*z 15)) +
      ((-a^(2:ℕ)*r-r^(2:ℕ))/(a^(4:ℕ))*z 8*z 16 +
      ((16*r)/(a^(2:ℕ))*z 9*z 10 +
      (a^(2:ℕ)*r+r^(2:ℕ))/(a^(4:ℕ))*z 10*z 13))))))

theorem readB0_4 (z : V) :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 0 4) =
      B0_4 a r z := by
  have f := Normal.forcing c.spec a
  rw [as_derivative,radial_second _ _ (along f _) (grade_r _ _),shift_eq c.spec]
  simp only [readR4 c hr,R4,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readL4 c hr]
  simp only [L4,
    show (X (3 : Fin 17) : P) = bx 3 by rfl,
    show (X (4 : Fin 17) : P) = bx 4 by rfl,
    show (X (6 : Fin 17) : P) = bx 6 by rfl,
    show (X (7 : Fin 17) : P) = bx 7 by rfl,
    show (X (10 : Fin 17) : P) = qx 1 by rfl,
    show (X (11 : Fin 17) : P) = qx 2 by rfl,dir_b,dir_q,dir_t]
  simp only [readY0_3 c hr,readY0_4 c hr,readY0_6 c hr,readY0_7 c hr,
    readE0_1 c hr,readE0_2 c hr,
    readS0_0 c hr,readS0_1 c hr,readS0_2 c hr,readS0_3 c hr,readS0_4 c hr,readS0_5 c hr,readS0_6 c hr,readS0_7 c hr,readS0_8 c hr,readS0_9 c hr,readS0_10 c hr,readS0_11 c hr,readS0_13 c hr]
  simp [B0_4,rate,
    Y0_3,Y0_4,Y0_6,Y0_7,
    E0_1,E0_2,
    S0_0,S0_1,S0_2,S0_3,S0_4,S0_5,S0_6,S0_7,S0_8,S0_9,S0_10,S0_11,S0_13]
  have good : Regular a r := regular c hr
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

end
end Ericksen.AppendixJ.Exact
