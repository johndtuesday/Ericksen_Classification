import AppendixJ.ExactPolar
import AppendixJ.ExactSpeed2
import AppendixJ.NormalForcing
import AppendixJ.ExactForce9
import AppendixJ.ExactLinear9
import AppendixJ.ExactBrackets2
import AppendixJ.ExactRestore2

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

def B2_9 (a r : ℂ) (z : V) : ℂ :=
      ((((((-5*a^(2:ℕ)-5)*z 0*z 5 +
      ((-2*a^(2:ℕ)-2)/(a)*z 0*z 8 +
      (-a^(4:ℕ)+5*a^(2:ℕ)*r-a^(2:ℕ)-r)/(a^(3:ℕ))*z 0*z 13)) +
      ((-3*a^(3:ℕ)-3*a)*z 1*z 5 +
      ((a^(2:ℕ)+1)*z 1*z 8 +
      (-a^(4:ℕ)-a^(2:ℕ)*r+3*a^(2:ℕ)-r)/(a^(2:ℕ))*z 1*z 13))) +
      (((2*a^(3:ℕ)*r+a^(3:ℕ)+2*a*r+a)/(4*(a^(2:ℕ)+r))*z 2*z 2 +
      ((a^(3:ℕ)+a)*z 2*z 4 +
      (-a^(2:ℕ)-1)/(2*a)*z 2*z 6)) +
      ((-a^(2:ℕ)-1)/(a)*z 2*z 10 +
      ((a^(2:ℕ)+1)*z 2*z 11 +
      (2*a^(2:ℕ))/(a^(2:ℕ)+r)*z 2*z 12)))) +
      (((5*a*z 3*z 3 +
      (8*a^(2:ℕ)*z 3*z 4 +
      (-a^(4:ℕ)+5*a^(2:ℕ)*r+3*a^(2:ℕ)-r)/(a^(2:ℕ))*z 3*z 6)) +
      (4*a*z 3*z 7 +
      (2*z 3*z 10 +
      4*a*z 3*z 11))) +
      ((4*a*z 3*z 12 +
      (2*z 3*z 14 +
      -z 3*z 15)) +
      ((-3*a^(2:ℕ)-3*r)/(2*a^(2:ℕ))*z 3*z 16 +
      ((2*a^(5:ℕ)+2*a^(3:ℕ)*r-5*a^(3:ℕ)+2*a*r)/(4*r)*z 4*z 4 +
      (21*a)/(2)*z 4*z 6))))) +
      (((((a^(4:ℕ)-a^(2:ℕ)*r+a^(2:ℕ)+r)/(r)*z 4*z 7 +
      (10*a*z 4*z 10 +
      (a^(4:ℕ)+a^(2:ℕ)*r+a^(2:ℕ)+r)/(r)*z 4*z 11)) +
      (-2*a*z 4*z 14 +
      ((a^(3:ℕ)+a)*z 5*z 5 +
      (5*a^(2:ℕ)+5)*z 5*z 8))) +
      (((-a^(2:ℕ)-1)*z 5*z 9 +
      ((a^(4:ℕ)+a^(2:ℕ)*r+5*a^(2:ℕ)+r)/(2*a^(2:ℕ))*z 5*z 13 +
      (a^(4:ℕ)+6*a^(2:ℕ)*r+a^(2:ℕ)+r)/(4*a^(3:ℕ))*z 6*z 6)) +
      (8*z 6*z 7 +
      ((a^(4:ℕ)+a^(2:ℕ)*r+a^(2:ℕ)+r)/(a^(3:ℕ))*z 6*z 10 +
      6*z 6*z 11)))) +
      ((((-a^(4:ℕ)-a^(2:ℕ)*r-a^(2:ℕ)-r)/(a^(3:ℕ))*z 6*z 14 +
      (2*a*z 7*z 7 +
      6*z 7*z 10)) +
      (2*a*z 7*z 11 +
      (-a*z 7*z 12 +
      -5*z 7*z 14))) +
      (((3*a^(2:ℕ)+3)/(a)*z 8*z 8 +
      ((-2*a^(2:ℕ)-2)/(a)*z 8*z 9 +
      (-7*a^(4:ℕ)-11*a^(2:ℕ)*r-7*a^(2:ℕ)-7*r)/(2*a^(3:ℕ))*z 8*z 13)) +
      ((-4*z 10*z 11 +
      -3*z 10*z 12) +
      (2*z 11*z 14 +
      -2*z 12*z 14))))))

theorem readB2_9 (z : V) :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 2 9) =
      B2_9 a r z := by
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
  simp only [readY2_3 c hr,readY2_4 c hr,
    readE2_1 c hr,readE2_2 c hr,readE2_3 c hr,readE2_5 c hr,
    readS2_0 c hr,readS2_1 c hr,readS2_3 c hr,readS2_4 c hr,readS2_5 c hr,readS2_6 c hr,readS2_8 c hr,readS2_9 c hr,readS2_10 c hr,readS2_11 c hr,readS2_12 c hr,readS2_13 c hr,readS2_14 c hr]
  simp [B2_9,rate,
    Y2_3,Y2_4,
    E2_1,E2_2,E2_3,E2_5,
    S2_0,S2_1,S2_3,S2_4,S2_5,S2_6,S2_8,S2_9,S2_10,S2_11,S2_12,S2_13,S2_14]
  have good : Regular a r := regular c hr
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

end
end Ericksen.AppendixJ.Exact
