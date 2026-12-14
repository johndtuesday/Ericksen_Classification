import AppendixJ.ExactPolar
import AppendixJ.ExactSpeed1
import AppendixJ.NormalForcing
import AppendixJ.ExactForce25
import AppendixJ.ExactLinear25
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

def B1_25 (a r : ℂ) (z : V) : ℂ :=
      ((((((4*a^(3:ℕ)+4*a)*z 0*z 5 +
      (a^(2:ℕ)+1)*z 0*z 8) +
      ((a^(4:ℕ)+a^(2:ℕ)*r-3*a^(2:ℕ)+r)/(2*a^(2:ℕ))*z 0*z 13 +
      ((a^(4:ℕ)+a^(2:ℕ))*z 1*z 5 +
      (-a^(3:ℕ)-a)*z 1*z 8))) +
      (((a^(4:ℕ)+a^(2:ℕ)*r-3*a^(2:ℕ)+r)/(2*a)*z 1*z 13 +
      ((-a^(4:ℕ)-a^(2:ℕ))/(4*(a^(2:ℕ)+r))*z 2*z 2 +
      (-a^(3:ℕ)-a)*z 2*z 3)) +
      ((a^(2:ℕ)+1)/(2)*z 2*z 6 +
      ((-a^(3:ℕ)-a)*z 2*z 7 +
      (a^(3:ℕ)+a)*z 2*z 11)))) +
      ((((3*a^(4:ℕ)+3*a^(2:ℕ)*r-a^(2:ℕ)+3*r)/(a^(2:ℕ)+r)*z 2*z 14 +
      ((a^(2:ℕ)+1)*z 2*z 15 +
      (2*a^(5:ℕ)+2*a^(3:ℕ)*r+2*a*r)/(r)*z 3*z 4)) +
      ((4*a^(4:ℕ)+4*a^(2:ℕ)*r-a^(2:ℕ)+4*r)/(a)*z 3*z 6 +
      ((2*a^(4:ℕ)-6*a^(2:ℕ)*r+2*r)/(r)*z 3*z 7 +
      (2*a^(4:ℕ)+2*a^(2:ℕ)*r+2*r)/(r)*z 3*z 11))) +
      (((49*a^(4:ℕ))/(4*r)*z 4*z 4 +
      ((-73*a^(2:ℕ))/(2)*z 4*z 6 +
      (16*a^(3:ℕ))/(r)*z 4*z 7)) +
      ((-a^(4:ℕ)-a^(2:ℕ)*r-r)/(r)*z 4*z 10 +
      ((a^(5:ℕ)+a^(3:ℕ)*r+24*a^(3:ℕ)+a*r)/(r)*z 4*z 11 +
      (a^(4:ℕ)+a^(2:ℕ)*r+r)/(r)*z 4*z 14))))) +
      (((((a^(4:ℕ)+a^(2:ℕ)*r+r)/(r)*z 4*z 15 +
      ((a^(4:ℕ)+a^(2:ℕ))*z 5*z 5 +
      (-5*a^(3:ℕ)-5*a)*z 5*z 8)) +
      ((4*a^(3:ℕ)+4*a)*z 5*z 9 +
      ((a^(4:ℕ)+a^(2:ℕ)*r+a^(2:ℕ)+r)/(a)*z 5*z 13 +
      (-a^(4:ℕ)+44*a^(2:ℕ)*r-a^(2:ℕ)-r)/(4*a^(2:ℕ))*z 6*z 6))) +
      ((-47*a*z 6*z 7 +
      ((a^(4:ℕ)+a^(2:ℕ)*r-12*a^(2:ℕ)+r)/(a^(2:ℕ))*z 6*z 10 +
      -19*a*z 6*z 11)) +
      (11*z 6*z 14 +
      (5*z 6*z 15 +
      (4*a^(4:ℕ)-6*a^(2:ℕ)*r+4*a^(2:ℕ)+4*r)/(r)*z 7*z 7)))) +
      (((-24*a*z 7*z 10 +
      ((6*a^(4:ℕ)+6*a^(2:ℕ)*r+16*a^(2:ℕ)+6*r)/(r)*z 7*z 11 +
      5*a^(2:ℕ)*z 7*z 12)) +
      (9*a*z 7*z 14 +
      ((-a^(2:ℕ)-1)*z 8*z 8 +
      (3*a^(2:ℕ)+3)*z 8*z 9))) +
      (((a^(4:ℕ)+a^(2:ℕ)*r+3*a^(2:ℕ)+r)/(2*a^(2:ℕ))*z 8*z 13 +
      ((-a^(4:ℕ)-a^(2:ℕ)*r-r)/(a^(2:ℕ))*z 9*z 13 +
      -4*z 10*z 10)) +
      (9*z 10*z 14 +
      ((2*a^(4:ℕ)+2*a^(2:ℕ)*r+12*a^(2:ℕ)+2*r)/(r)*z 11*z 11 +
      -5*z 14*z 14))))))

theorem readB1_25 (z : V) :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 1 25) =
      B1_25 a r z := by
  have f := Normal.forcing c.spec a
  rw [as_derivative,radial_second _ _ (along f _) (grade_r _ _),shift_eq c.spec]
  simp only [readR25 c hr,R25,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readL25 c hr]
  simp only [L25,
    show (X (8 : Fin 17) : P) = bx 8 by rfl,
    show (X (13 : Fin 17) : P) = qx 4 by rfl,dir_b,dir_q,dir_t]
  simp only [readY1_8 c hr,
    readE1_4 c hr,
    readS1_0 c hr,readS1_1 c hr,readS1_2 c hr,readS1_3 c hr,readS1_4 c hr,readS1_5 c hr,readS1_6 c hr,readS1_7 c hr,readS1_8 c hr,readS1_9 c hr,readS1_10 c hr,readS1_11 c hr,readS1_13 c hr,readS1_14 c hr]
  simp [B1_25,rate,
    Y1_8,
    E1_4,
    S1_0,S1_1,S1_2,S1_3,S1_4,S1_5,S1_6,S1_7,S1_8,S1_9,S1_10,S1_11,S1_13,S1_14]
  have good : Regular a r := regular c hr
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

end
end Ericksen.AppendixJ.Exact
