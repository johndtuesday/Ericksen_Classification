import AppendixJ.ExactPolar
import AppendixJ.ExactSpeed2
import AppendixJ.NormalForcing
import AppendixJ.ExactForce0
import AppendixJ.ExactLinear0
import AppendixJ.ExactBrackets2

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

def B2_0 (a r : ℂ) (z : V) : ℂ :=
      (((((-6*z 0*z 10 +
      -6*a*z 0*z 11) +
      (-4*a*z 0*z 12 +
      4*z 0*z 14)) +
      ((-5*z 0*z 15 +
      (-2*a^(2:ℕ)-2*r)/(a^(2:ℕ))*z 0*z 16) +
      (-6*a*z 1*z 10 +
      (-2*a^(2:ℕ)*z 1*z 12 +
      4*a*z 1*z 14)))) +
      ((((2*a^(2:ℕ)+2)*z 2*z 8 +
      (r)/(2)*z 2*z 13) +
      (-a^(2:ℕ)*z 3*z 5 +
      2*a*z 3*z 8)) +
      (((-a^(2:ℕ)-r)/(a)*z 3*z 13 +
      a^(3:ℕ)*z 4*z 5) +
      ((-2*a^(4:ℕ)-a^(2:ℕ)*r-2*a^(2:ℕ)-2*r)/(r)*z 4*z 8 +
      ((a^(2:ℕ)+r)/(2)*z 4*z 13 +
      (a^(4:ℕ)+a^(2:ℕ)*r+a^(2:ℕ)+r)/(a)*z 5*z 6))))) +
      ((((-a^(2:ℕ)*z 5*z 7 +
      -4*a*z 5*z 10) +
      (-a^(2:ℕ)*z 5*z 11 +
      3*a^(2:ℕ)*z 5*z 12)) +
      ((-4*a*z 5*z 14 +
      (-a^(4:ℕ)-a^(2:ℕ)*r-a^(2:ℕ)-r)/(a^(2:ℕ))*z 6*z 8) +
      ((2*a^(2:ℕ)+2*r)/(a^(2:ℕ))*z 6*z 13 +
      ((-2*a^(4:ℕ)-2*a^(2:ℕ)-2*r)/(a*r)*z 7*z 8 +
      (-3*a^(2:ℕ)-3*r)/(2*a)*z 7*z 13)))) +
      (((4*z 8*z 10 +
      (-2*a^(4:ℕ)+3*a^(2:ℕ)*r-2*a^(2:ℕ)-2*r)/(a*r)*z 8*z 11) +
      (-4*a*z 8*z 12 +
      (4*z 8*z 14 +
      z 8*z 15))) +
      (((-a^(2:ℕ)-r)/(2*a^(2:ℕ))*z 8*z 16 +
      -5*z 9*z 10) +
      (z 9*z 14 +
      ((-2*a^(2:ℕ)-2*r)/(a^(2:ℕ))*z 10*z 13 +
      (-a^(2:ℕ)-r)/(2*a^(2:ℕ))*z 13*z 14))))))

theorem readB2_0 (z : V) :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 2 0) =
      B2_0 a r z := by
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
  simp only [readY2_0 (r := r),readY2_1 (r := r),readY2_5 (r := r),readY2_8 (r := r),
    readS2_0 c hr,readS2_1 c hr,readS2_2 c hr,readS2_3 c hr,readS2_4 c hr,readS2_5 c hr,readS2_6 c hr,readS2_7 c hr,readS2_8 c hr,readS2_9 c hr,readS2_10 c hr,readS2_11 c hr,readS2_12 c hr,readS2_13 c hr]
  simp [B2_0,rate,
    Y2_0,Y2_1,Y2_5,Y2_8,
    S2_0,S2_1,S2_2,S2_3,S2_4,S2_5,S2_6,S2_7,S2_8,S2_9,S2_10,S2_11,S2_12,S2_13,
    second,restore,zeroTail]
  have good : Regular a r := regular c hr
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

end
end Ericksen.AppendixJ.Exact
