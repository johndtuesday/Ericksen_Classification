import AppendixJ.ExactPolar
import AppendixJ.ExactSpeed1
import AppendixJ.NormalForcing
import AppendixJ.ExactForce1
import AppendixJ.ExactLinear1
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

def B1_1 (a r : ℂ) (z : V) : ℂ :=
      (((((10*z 0*z 0 +
      (27*a*z 0*z 1 +
      12*a*z 0*z 5)) +
      (-12*z 0*z 8 +
      (13*z 0*z 9 +
      (3*a^(2:ℕ)+3*r)/(a^(2:ℕ))*z 0*z 13))) +
      ((10*a^(2:ℕ)*z 1*z 1 +
      (15*a^(2:ℕ)*z 1*z 5 +
      -21*a*z 1*z 8)) +
      ((13*a*z 1*z 9 +
      (3*a^(2:ℕ)+3*r)/(a)*z 1*z 13) +
      ((-21*a^(2:ℕ))/(4*(a^(2:ℕ)+r))*z 2*z 2 +
      6*a*z 2*z 3)))) +
      (((3*a^(2:ℕ)*z 2*z 4 +
      ((21)/(2)*z 2*z 6 +
      7*a*z 2*z 7)) +
      ((15*z 2*z 10 +
      -3*a*z 2*z 11) +
      (-9*z 2*z 14 +
      -4*z 2*z 15))) +
      (((-5*a^(2:ℕ))/(a^(2:ℕ)+1)*z 3*z 3 +
      ((-6*a^(3:ℕ))/(a^(2:ℕ)+1)*z 3*z 4 +
      (3*a*r-4*a)/(a^(2:ℕ)+1)*z 3*z 6)) +
      (((-4*a^(2:ℕ))/(a^(2:ℕ)+1)*z 3*z 7 +
      (-4*a)/(a^(2:ℕ)+1)*z 3*z 10) +
      ((-3*a^(2:ℕ))/(a^(2:ℕ)+1)*z 3*z 11 +
      (a^(2:ℕ))/(a^(2:ℕ)+1)*z 3*z 12))))) +
      (((((12*a^(6:ℕ)+12*a^(4:ℕ)*r-39*a^(4:ℕ)+12*a^(2:ℕ)*r)/(4*r*(a^(2:ℕ)+1))*z 4*z 4 +
      ((21*a^(2:ℕ))/(2*(a^(2:ℕ)+1))*z 4*z 6 +
      (-12*a^(5:ℕ)-9*a^(3:ℕ)*r-24*a^(3:ℕ)-12*a*r)/(r*(a^(2:ℕ)+1))*z 4*z 7)) +
      ((a^(4:ℕ)-2*a^(2:ℕ)*r+r)/(r*(a^(2:ℕ)+1))*z 4*z 10 +
      ((-11*a^(5:ℕ)-11*a^(3:ℕ)*r-20*a^(3:ℕ)-11*a*r)/(r*(a^(2:ℕ)+1))*z 4*z 11 +
      (-a^(4:ℕ)-a^(2:ℕ)*r-r)/(r*(a^(2:ℕ)+1))*z 4*z 14))) +
      (((-a^(4:ℕ)-a^(2:ℕ)*r-r)/(r*(a^(2:ℕ)+1))*z 4*z 15 +
      (-3*a^(2:ℕ)*z 5*z 5 +
      12*a*z 5*z 8)) +
      (((-13*a^(4:ℕ)-12*a^(2:ℕ)*r-5*a^(2:ℕ)-13*r)/(4*a^(2:ℕ)*(a^(2:ℕ)+1))*z 6*z 6 +
      (16*a)/(a^(2:ℕ)+1)*z 6*z 7) +
      ((-6*a^(4:ℕ)-3*a^(2:ℕ)*r-a^(2:ℕ)-6*r)/(a^(2:ℕ)*(a^(2:ℕ)+1))*z 6*z 10 +
      (5*a)/(a^(2:ℕ)+1)*z 6*z 11)))) +
      ((((-3)/(a^(2:ℕ)+1)*z 6*z 14 +
      ((-1)/(a^(2:ℕ)+1)*z 6*z 15 +
      (-12*a^(4:ℕ)-8*a^(2:ℕ)*r-14*a^(2:ℕ)-12*r)/(r*(a^(2:ℕ)+1))*z 7*z 7)) +
      (((8*a)/(a^(2:ℕ)+1)*z 7*z 10 +
      (-20*a^(4:ℕ)-17*a^(2:ℕ)*r-24*a^(2:ℕ)-20*r)/(r*(a^(2:ℕ)+1))*z 7*z 11) +
      ((3*a^(2:ℕ))/(a^(2:ℕ)+1)*z 7*z 12 +
      (-3*a)/(a^(2:ℕ)+1)*z 7*z 14))) +
      ((-6*z 8*z 8 +
      (-3*z 8*z 9 +
      (3*a^(2:ℕ)+3*r)/(a^(2:ℕ))*z 8*z 13)) +
      ((-3*z 9*z 9 +
      (2)/(a^(2:ℕ)+1)*z 10*z 10) +
      ((-2)/(a^(2:ℕ)+1)*z 10*z 14 +
      (-8*a^(4:ℕ)-8*a^(2:ℕ)*r-10*a^(2:ℕ)-8*r)/(r*(a^(2:ℕ)+1))*z 11*z 11))))))

theorem readB1_1 (z : V) :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 1 1) =
      B1_1 a r z := by
  have f := Normal.forcing c.spec a
  rw [as_derivative,radial_second _ _ (along f _) (grade_r _ _),shift_eq c.spec]
  simp only [readR1 c hr,R1,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readL1 c hr]
  simp only [L1,
    show (X (0 : Fin 17) : P) = bx 0 by rfl,
    show (X (1 : Fin 17) : P) = bx 1 by rfl,
    show (X (9 : Fin 17) : P) = qx 0 by rfl,dir_b,dir_q,dir_t]
  simp only [readY1_0 c hr,readY1_1 (r := r),
    readE1_0 c hr,
    readS1_0 c hr,readS1_1 c hr,readS1_2 c hr,readS1_3 c hr,readS1_4 c hr,readS1_6 c hr,readS1_7 c hr,readS1_9 c hr,readS1_10 c hr,readS1_11 c hr,readS1_14 c hr]
  simp [B1_1,rate,
    Y1_0,Y1_1,
    E1_0,
    S1_0,S1_1,S1_2,S1_3,S1_4,S1_6,S1_7,S1_9,S1_10,S1_11,S1_14]
  have good : Regular a r := regular c hr
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

end
end Ericksen.AppendixJ.Exact
