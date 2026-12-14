import AppendixJ.ExactPolar
import AppendixJ.ExactSpeed1
import AppendixJ.NormalForcing
import AppendixJ.ExactForce2
import AppendixJ.ExactLinear2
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

def B1_2 (a r : ℂ) (z : V) : ℂ :=
      ((((((72*a^(2:ℕ)+72*r)*z 0*z 3 +
      (6*a^(3:ℕ)+6*a*r)/(r)*z 0*z 4) +
      ((46*a^(2:ℕ)+46*r)/(a)*z 0*z 6 +
      ((30*a^(2:ℕ)*r+10*a^(2:ℕ)+30*r^(2:ℕ)+10*r)/(r)*z 0*z 7 +
      (76*a^(2:ℕ)+76*r)/(a)*z 0*z 10))) +
      (((8*a^(2:ℕ)+8*r)/(r)*z 0*z 11 +
      (-4*a^(2:ℕ)-4*r)/(a)*z 0*z 14) +
      ((4*a^(3:ℕ)+4*a*r)/(r)*z 1*z 3 +
      ((-14*a^(4:ℕ)-14*a^(2:ℕ)*r)/(r)*z 1*z 4 +
      (32*a^(2:ℕ)*r-18*a^(2:ℕ)+32*r^(2:ℕ)-18*r)/(r)*z 1*z 6)))) +
      ((((40*a^(3:ℕ)+40*a*r)/(r)*z 1*z 7 +
      (4*a^(2:ℕ)+4*r)/(r)*z 1*z 10) +
      ((8*a^(3:ℕ)+8*a*r)/(r)*z 1*z 11 +
      ((-8*a^(2:ℕ)-8*r)/(r)*z 1*z 14 +
      (-8*a^(2:ℕ)-8*r)/(r)*z 1*z 15))) +
      (((-4*a^(2:ℕ)-4*r)/(a)*z 2*z 13 +
      (-6*a^(3:ℕ)*r-2*a^(3:ℕ)-6*a*r^(2:ℕ)-2*a*r)/(r)*z 3*z 5) +
      ((10*a^(2:ℕ)*r-4*a^(2:ℕ)+10*r^(2:ℕ)-4*r)/(r)*z 3*z 8 +
      ((-4*a^(2:ℕ)-4*r)/(r)*z 3*z 9 +
      (a^(4:ℕ)*r+a^(4:ℕ)+2*a^(2:ℕ)*r^(2:ℕ)+2*a^(2:ℕ)*r+r^(3:ℕ)+r^(2:ℕ))/(a^(2:ℕ)*r)*z 3*z 13))))) +
      (((((-10*a^(4:ℕ)-10*a^(2:ℕ)*r)/(r)*z 4*z 5 +
      (2*a^(3:ℕ)+2*a*r)/(r)*z 4*z 8) +
      ((-34*a^(3:ℕ)-34*a*r)/(r)*z 4*z 9 +
      ((-6*a^(4:ℕ)-12*a^(2:ℕ)*r-6*r^(2:ℕ))/(a*r)*z 4*z 13 +
      (16*a^(2:ℕ)*r-6*a^(2:ℕ)+16*r^(2:ℕ)-6*r)/(r)*z 5*z 6))) +
      (((4*a^(3:ℕ)*r-18*a^(3:ℕ)+4*a*r^(2:ℕ)-18*a*r)/(r)*z 5*z 7 +
      (-2*a^(2:ℕ)-2*r)/(r)*z 5*z 10) +
      ((-4*a^(3:ℕ)-4*a*r)/(r)*z 5*z 11 +
      ((4*a^(2:ℕ)+4*r)/(r)*z 5*z 14 +
      (-2*a^(2:ℕ)-2*r)/(r)*z 5*z 15)))) +
      ((((-22*a^(2:ℕ)*r+2*a^(2:ℕ)-22*r^(2:ℕ)+2*r)/(a*r)*z 6*z 8 +
      (18*a^(2:ℕ)+18*r)/(a)*z 6*z 9) +
      ((a^(4:ℕ)+2*a^(2:ℕ)*r+r^(2:ℕ))/(a^(3:ℕ))*z 6*z 13 +
      ((2*a^(2:ℕ)*r-8*a^(2:ℕ)+2*r^(2:ℕ)-8*r)/(r)*z 7*z 8 +
      (-20*a^(2:ℕ)-20*r)/(r)*z 7*z 9))) +
      (((2*a^(4:ℕ)+4*a^(2:ℕ)*r+2*r^(2:ℕ))/(a^(2:ℕ)*r)*z 7*z 13 +
      ((-18*a^(2:ℕ)*r+2*a^(2:ℕ)-18*r^(2:ℕ)+2*r)/(a*r)*z 8*z 10 +
      (-6*a^(2:ℕ)-6*r)/(r)*z 8*z 11)) +
      ((-2*a^(2:ℕ)*r-2*a^(2:ℕ)-2*r^(2:ℕ)-2*r)/(a*r)*z 8*z 14 +
      ((-12*a^(2:ℕ)-12*r)/(r)*z 9*z 11 +
      (-a^(4:ℕ)-2*a^(2:ℕ)*r-r^(2:ℕ))/(a^(2:ℕ)*r)*z 11*z 13))))))

theorem readB1_2 (z : V) :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 1 2) =
      B1_2 a r z := by
  have f := Normal.forcing c.spec a
  rw [as_derivative,radial_second _ _ (along f _) (grade_r _ _),shift_eq c.spec]
  simp only [readR2 c hr,R2,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readL2 c hr]
  simp only [L2,
    show (X (3 : Fin 17) : P) = bx 3 by rfl,
    show (X (4 : Fin 17) : P) = bx 4 by rfl,
    show (X (6 : Fin 17) : P) = bx 6 by rfl,
    show (X (7 : Fin 17) : P) = bx 7 by rfl,
    show (X (10 : Fin 17) : P) = qx 1 by rfl,
    show (X (11 : Fin 17) : P) = qx 2 by rfl,dir_b,dir_q,dir_t]
  simp only [readY1_3 c hr,readY1_4 c hr,readY1_6 c hr,readY1_7 c hr,
    readE1_1 c hr,readE1_2 c hr,
    readS1_0 c hr,readS1_1 c hr,readS1_3 c hr,readS1_4 c hr,readS1_5 c hr,readS1_6 c hr,readS1_7 c hr,readS1_8 c hr,readS1_9 c hr,readS1_10 c hr,readS1_11 c hr,readS1_13 c hr]
  simp [B1_2,rate,
    Y1_3,Y1_4,Y1_6,Y1_7,
    E1_1,E1_2,
    S1_0,S1_1,S1_3,S1_4,S1_5,S1_6,S1_7,S1_8,S1_9,S1_10,S1_11,S1_13]
  have good : Regular a r := regular c hr
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

end
end Ericksen.AppendixJ.Exact
