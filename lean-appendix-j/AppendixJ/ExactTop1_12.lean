import AppendixJ.ExactPolar
import AppendixJ.ExactSpeed1
import AppendixJ.NormalForcing
import AppendixJ.ExactForce12
import AppendixJ.ExactLinear12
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

def B1_12 (a r : ℂ) (z : V) : ℂ :=
      ((((((-7*a^(2:ℕ)-7)*z 0*z 5 +
      (-6*a^(2:ℕ)-6)/(a)*z 0*z 8) +
      ((-2*a^(4:ℕ)+4*a^(2:ℕ)*r-2*a^(2:ℕ)-2*r)/(a^(3:ℕ))*z 0*z 13 +
      ((-a^(3:ℕ)-a)*z 1*z 5 +
      (-5*a^(2:ℕ)-5)*z 1*z 8))) +
      (((a^(3:ℕ)+a)/(4*(a^(2:ℕ)+r))*z 2*z 2 +
      ((-4*a^(2:ℕ)-4)*z 2*z 3 +
      (-2*a^(3:ℕ)-2*a)/(r)*z 2*z 4)) +
      ((-5*a^(2:ℕ)-5)/(2*a)*z 2*z 6 +
      ((-2*a^(2:ℕ)*r-2*a^(2:ℕ)-2*r-2)/(r)*z 2*z 7 +
      (-4*a^(2:ℕ)-4)/(a)*z 2*z 10)))) +
      ((((-2*a^(2:ℕ)-2)/(r)*z 2*z 11 +
      (-a^(4:ℕ)+3*a^(2:ℕ)*r-a^(2:ℕ)-r)/(a*(a^(2:ℕ)+r))*z 2*z 14) +
      (2*a*z 3*z 3 +
      (30*a^(2:ℕ)*z 3*z 4 +
      (2*a^(4:ℕ)+5*a^(2:ℕ)*r-6*a^(2:ℕ)+2*r)/(a^(2:ℕ))*z 3*z 6))) +
      ((2*a*z 3*z 7 +
      (-4*z 3*z 10 +
      2*a*z 3*z 11)) +
      (5*z 3*z 14 +
      (-4*z 3*z 15 +
      (-5*a^(2:ℕ)-5*r)/(2*a^(2:ℕ))*z 3*z 16))))) +
      (((((-49*a^(3:ℕ))/(4*r)*z 4*z 4 +
      (4*a^(4:ℕ)+53*a^(2:ℕ)*r+4*a^(2:ℕ)+4*r)/(2*a*r)*z 4*z 6) +
      ((-a^(2:ℕ)*r-a^(2:ℕ))/(r)*z 4*z 7 +
      (25*a*z 4*z 10 +
      (-a^(2:ℕ))/(r)*z 4*z 11))) +
      ((a*z 4*z 14 +
      ((a^(3:ℕ)+a)*z 5*z 5 +
      (a^(2:ℕ)+1)*z 5*z 8)) +
      ((-a^(2:ℕ)-1)*z 5*z 9 +
      ((-a^(4:ℕ)-a^(2:ℕ)*r-a^(2:ℕ)-r)/(2*a^(2:ℕ))*z 5*z 13 +
      (9*a^(4:ℕ)-4*a^(2:ℕ)*r+9*a^(2:ℕ)+9*r)/(4*a^(3:ℕ))*z 6*z 6)))) +
      ((((2*a^(4:ℕ)+a^(2:ℕ)*r+2*a^(2:ℕ)+2*r)/(a^(2:ℕ)*r)*z 6*z 7 +
      ((4*a^(4:ℕ)+a^(2:ℕ)*r+4*a^(2:ℕ)+4*r)/(a^(3:ℕ))*z 6*z 10 +
      (2*a^(4:ℕ)-3*a^(2:ℕ)*r+2*a^(2:ℕ)+2*r)/(a^(2:ℕ)*r)*z 6*z 11)) +
      (-5*z 6*z 12 +
      (4*a*z 7*z 7 +
      2*z 7*z 10))) +
      ((-5*a*z 7*z 12 +
      ((5*a^(2:ℕ)+5)/(a)*z 8*z 8 +
      (-4*a^(2:ℕ)-4)/(a)*z 8*z 9)) +
      ((-2*a^(4:ℕ)-3*a^(2:ℕ)*r-2*a^(2:ℕ)-2*r)/(a^(3:ℕ))*z 8*z 13 +
      (-2*z 10*z 11 +
      -5*z 10*z 12))))))

theorem readB1_12 (z : V) :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 1 12) =
      B1_12 a r z := by
  have f := Normal.forcing c.spec a
  rw [as_derivative,radial_second _ _ (along f _) (grade_r _ _),shift_eq c.spec]
  simp only [readR12 c hr,R12,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readL12 c hr]
  simp only [L12,
    show (X (5 : Fin 17) : P) = bx 5 by rfl,
    show (X (13 : Fin 17) : P) = qx 4 by rfl,dir_b,dir_q,dir_t]
  simp only [readY1_5 c hr,
    readE1_4 c hr,
    readS1_0 c hr,readS1_1 c hr,readS1_2 c hr,readS1_3 c hr,readS1_4 c hr,readS1_5 c hr,readS1_6 c hr,readS1_7 c hr,readS1_8 c hr,readS1_9 c hr,readS1_10 c hr,readS1_11 c hr,readS1_12 c hr,readS1_13 c hr]
  simp [B1_12,rate,
    Y1_5,
    E1_4,
    S1_0,S1_1,S1_2,S1_3,S1_4,S1_5,S1_6,S1_7,S1_8,S1_9,S1_10,S1_11,S1_12,S1_13]
  have good : Regular a r := regular c hr
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

end
end Ericksen.AppendixJ.Exact
