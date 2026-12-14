import AppendixJ.ExactPolar
import AppendixJ.ExactSpeed1
import AppendixJ.NormalForcing
import AppendixJ.ExactForce11
import AppendixJ.ExactLinear11
import AppendixJ.ExactBrackets1
import AppendixJ.ExactRestore1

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

def B1_11 (a r : ℂ) (z : V) : ℂ :=
      ((((((4*a^(4:ℕ)+4*a^(2:ℕ)*r+4*a^(2:ℕ)+4*r)/(a)*z 0*z 5 +
      (12*a^(4:ℕ)+12*a^(2:ℕ)*r+12*a^(2:ℕ)+12*r)/(a^(2:ℕ))*z 0*z 8) +
      ((4*a^(2:ℕ)+4*r)/(a^(2:ℕ))*z 0*z 13 +
      ((2*a^(4:ℕ)+2*a^(2:ℕ)*r+2*a^(2:ℕ)+2*r)*z 1*z 5 +
      (4*a^(2:ℕ)+4*r)/(a)*z 1*z 13))) +
      (((-a^(2:ℕ)*r+2*a^(2:ℕ)-r+2)/(2)*z 2*z 2 +
      ((-a^(4:ℕ)-a^(2:ℕ)*r-a^(2:ℕ)-r)*z 2*z 4 +
      (-2*a^(4:ℕ)-2*a^(2:ℕ)*r-2*a^(2:ℕ)-2*r)/(a^(2:ℕ))*z 2*z 6)) +
      (12*z 2*z 14 +
      ((-2*a^(2:ℕ)-2*r)/(a^(2:ℕ))*z 2*z 16 +
      (20*a^(2:ℕ)+20*r)*z 3*z 3)))) +
      ((((12*a^(3:ℕ)+12*a*r)/(r)*z 3*z 4 +
      (26*a^(2:ℕ)+26*r)/(a)*z 3*z 6) +
      ((16*a^(2:ℕ)*r+12*a^(2:ℕ)+16*r^(2:ℕ)+12*r)/(r)*z 3*z 7 +
      ((28*a^(2:ℕ)+28*r)/(a)*z 3*z 10 +
      (12*a^(2:ℕ)+12*r)/(r)*z 3*z 11))) +
      (((2*a^(2:ℕ)+2*r)*z 3*z 12 +
      ((-4*a^(2:ℕ)-4*r)/(a)*z 3*z 14 +
      (-a^(6:ℕ)-2*a^(4:ℕ)*r+38*a^(4:ℕ)-a^(2:ℕ)*r^(2:ℕ)+37*a^(2:ℕ)*r-r^(2:ℕ))/(2*r)*z 4*z 4)) +
      ((-3*a^(2:ℕ)-3*r)*z 4*z 6 +
      ((20*a^(3:ℕ)+20*a*r)/(r)*z 4*z 7 +
      (2*a^(2:ℕ)+2*r)/(r)*z 4*z 10))))) +
      (((((2*a^(3:ℕ)+2*a*r)/(r)*z 4*z 11 +
      (-8*a^(3:ℕ)-8*a*r)/(r)*z 4*z 12) +
      ((-2*a^(2:ℕ)-2*r)/(r)*z 4*z 14 +
      ((-2*a^(2:ℕ)-2*r)/(r)*z 4*z 15 +
      (4*a^(4:ℕ)+4*a^(2:ℕ)*r+4*a^(2:ℕ)+4*r)/(a)*z 5*z 8))) +
      (((2*a^(6:ℕ)-a^(4:ℕ)*r-6*a^(4:ℕ)-3*a^(2:ℕ)*r^(2:ℕ)-4*a^(2:ℕ)*r+2*r^(2:ℕ))/(2*a^(4:ℕ))*z 6*z 6 +
      ((18*a^(2:ℕ)+18*r)/(a)*z 6*z 7 +
      (2*a^(2:ℕ)+2*r)/(a^(2:ℕ))*z 6*z 10)) +
      ((6*a^(2:ℕ)+6*r)/(a)*z 6*z 11 +
      ((-6*a^(2:ℕ)-6*r)/(a^(2:ℕ))*z 6*z 14 +
      (-2*a^(2:ℕ)-2*r)/(a^(2:ℕ))*z 6*z 15)))) +
      ((((8*a^(2:ℕ)+8*r)/(r)*z 7*z 7 +
      (8*a^(2:ℕ)+8*r)/(a)*z 7*z 10) +
      ((4*a^(2:ℕ)+4*r)/(r)*z 7*z 11 +
      ((-8*a^(2:ℕ)-8*r)/(r)*z 7*z 12 +
      (-2*a^(2:ℕ)-2*r)/(a)*z 7*z 14))) +
      (((-2*a^(2:ℕ)-2*r)/(a^(2:ℕ))*z 8*z 13 +
      ((-2*a^(2:ℕ)-2*r)/(a^(2:ℕ))*z 9*z 13 +
      (-4*a^(2:ℕ)-4*r)/(a^(2:ℕ))*z 10*z 10)) +
      ((-6*a^(2:ℕ)-6*r)/(a^(2:ℕ))*z 10*z 14 +
      ((-4*a^(2:ℕ)-4*r)/(r)*z 11*z 11 +
      (-8*a^(2:ℕ)-8*r)/(r)*z 11*z 12))))))

theorem readB1_11 (z : V) :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 1 11) =
      B1_11 a r z := by
  have f := Normal.forcing c.spec a
  rw [as_derivative,radial_second _ _ (along f _) (grade_r _ _),shift_eq c.spec]
  simp only [readR11 c hr,R11,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readL11 c hr]
  simp only [L11,
    show (X (8 : Fin 17) : P) = bx 8 by rfl,
    show (X (13 : Fin 17) : P) = qx 4 by rfl,dir_b,dir_q,dir_t]
  simp only [readY1_8 c hr,
    readE1_4 c hr,
    readS1_0 c hr,readS1_1 c hr,readS1_2 c hr,readS1_3 c hr,readS1_4 c hr,readS1_6 c hr,readS1_7 c hr,readS1_8 c hr,readS1_10 c hr,readS1_11 c hr,readS1_12 c hr,readS1_13 c hr,readS1_14 c hr]
  simp [B1_11,rate,
    Y1_8,
    E1_4,
    S1_0,S1_1,S1_2,S1_3,S1_4,S1_6,S1_7,S1_8,S1_10,S1_11,S1_12,S1_13,S1_14]
  have good : Regular a r := regular c hr
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

end
end Ericksen.AppendixJ.Exact
