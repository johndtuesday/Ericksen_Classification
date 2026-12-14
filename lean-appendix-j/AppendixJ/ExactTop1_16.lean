import AppendixJ.ExactPolar
import AppendixJ.ExactSpeed1
import AppendixJ.NormalForcing
import AppendixJ.ExactForce16
import AppendixJ.ExactLinear16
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

def B1_16 (a r : ℂ) (z : V) : ℂ :=
      ((((((-6*r)/(a)*z 0*z 13 +
      (2*a^(3:ℕ)+2*a)*z 1*z 5) +
      ((3*a^(2:ℕ)+3)*z 1*z 8 +
      ((-a^(4:ℕ)-a^(2:ℕ)*r-a^(2:ℕ)-r)/(a^(2:ℕ))*z 1*z 13 +
      (-a^(3:ℕ)*r-a*r)/(4*(a^(2:ℕ)+r))*z 2*z 2))) +
      (((a^(2:ℕ)+1)*z 2*z 3 +
      ((-a^(3:ℕ)-a)/(2)*z 2*z 4 +
      (a^(2:ℕ)+1)*z 2*z 7)) +
      ((a^(2:ℕ)+1)*z 2*z 11 +
      ((-4*a*r)/(a^(2:ℕ)+r)*z 2*z 14 +
      -10*a^(2:ℕ)*z 3*z 4)))) +
      ((((-a^(4:ℕ)-14*a^(2:ℕ)*r-a^(2:ℕ)-r)/(a^(2:ℕ))*z 3*z 6 +
      -4*a*z 3*z 7) +
      (-2*z 3*z 10 +
      (2*a*z 3*z 11 +
      2*z 3*z 14))) +
      ((2*z 3*z 15 +
      ((-a^(5:ℕ)-a^(3:ℕ)*r-24*a^(3:ℕ)-a*r)/(4*r)*z 4*z 4 +
      (27*a)/(2)*z 4*z 6)) +
      ((a^(4:ℕ)-8*a^(2:ℕ)*r-6*a^(2:ℕ)+r)/(r)*z 4*z 7 +
      (-15*a*z 4*z 10 +
      (a^(4:ℕ)+a^(2:ℕ)*r-6*a^(2:ℕ)+r)/(r)*z 4*z 11))))) +
      ((((2*a^(2:ℕ)*z 4*z 12 +
      5*a*z 4*z 14) +
      ((-a^(3:ℕ)-a)*z 5*z 5 +
      ((-3*a^(2:ℕ)-3)*z 5*z 8 +
      (-2*a^(2:ℕ)-2)*z 5*z 9))) +
      (((a^(4:ℕ)+2*a^(2:ℕ)*r+a^(2:ℕ)+r)/(a^(2:ℕ))*z 5*z 13 +
      ((-67*r)/(4*a)*z 6*z 6 +
      17*z 6*z 7)) +
      ((-7*r)/(a)*z 6*z 10 +
      (13*z 6*z 11 +
      z 6*z 12)))) +
      (((-4*a*z 7*z 7 +
      (4*z 7*z 10 +
      -4*a*z 7*z 11)) +
      (a*z 7*z 12 +
      (z 7*z 14 +
      2*z 7*z 15))) +
      (((-a^(2:ℕ)-r)/(2*a^(2:ℕ))*z 7*z 16 +
      ((3*r)/(a)*z 8*z 13 +
      2*z 10*z 11)) +
      (z 10*z 12 +
      (2*z 11*z 14 +
      -z 12*z 14))))))

theorem readB1_16 (z : V) :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 1 16) =
      B1_16 a r z := by
  have f := Normal.forcing c.spec a
  rw [as_derivative,radial_second _ _ (along f _) (grade_r _ _),shift_eq c.spec]
  simp only [readR16 c hr,R16,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readL16 c hr]
  simp only [L16,
    show (X (5 : Fin 17) : P) = bx 5 by rfl,
    show (X (13 : Fin 17) : P) = qx 4 by rfl,dir_b,dir_q,dir_t]
  simp only [readY1_5 c hr,
    readE1_4 c hr,
    readS1_0 c hr,readS1_1 c hr,readS1_2 c hr,readS1_3 c hr,readS1_4 c hr,readS1_5 c hr,readS1_6 c hr,readS1_7 c hr,readS1_8 c hr,readS1_10 c hr,readS1_11 c hr,readS1_12 c hr,readS1_13 c hr,readS1_14 c hr]
  simp [B1_16,rate,
    Y1_5,
    E1_4,
    S1_0,S1_1,S1_2,S1_3,S1_4,S1_5,S1_6,S1_7,S1_8,S1_10,S1_11,S1_12,S1_13,S1_14]
  have good : Regular a r := regular c hr
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

end
end Ericksen.AppendixJ.Exact
