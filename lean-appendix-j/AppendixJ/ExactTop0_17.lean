import AppendixJ.ExactPolar
import AppendixJ.ExactSpeed0
import AppendixJ.NormalForcing
import AppendixJ.ExactForce17
import AppendixJ.ExactLinear17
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

def B0_17 (a r : ℂ) (z : V) : ℂ :=
      ((((-2*z 0*z 12 +
      ((-2)/(a)*z 0*z 14 +
      -2*a*z 1*z 12)) +
      ((a^(2:ℕ)+1)*z 2*z 5 +
      ((a^(2:ℕ)+1)/(a)*z 2*z 8 +
      (1-r)/(2*a)*z 2*z 13))) +
      (((2*a^(4:ℕ)-a^(2:ℕ)+2*r)/(a)*z 3*z 5 +
      (-2*z 3*z 8 +
      (-9*a^(2:ℕ)-9*r)/(2*a^(2:ℕ))*z 3*z 13)) +
      ((3*a^(2:ℕ)*z 4*z 5 +
      2*a*z 4*z 8) +
      ((-7*a^(2:ℕ)-7*r)/(2*a)*z 4*z 13 +
      (a^(4:ℕ)-a^(2:ℕ)*r+a^(2:ℕ)+r)/(a^(2:ℕ))*z 5*z 6)))) +
      ((((2*a^(4:ℕ)+2*r)/(a^(2:ℕ))*z 5*z 10 +
      (-3*a*z 5*z 11 +
      -9*a*z 5*z 12)) +
      ((z 5*z 14 +
      -z 5*z 15) +
      ((-3*a^(2:ℕ)-3*r)/(2*a^(2:ℕ))*z 5*z 16 +
      (-3*a^(4:ℕ)-3*a^(2:ℕ)*r-3*a^(2:ℕ)-3*r)/(a^(3:ℕ))*z 6*z 8))) +
      (((-a^(6:ℕ)-2*a^(4:ℕ)*r-2*a^(4:ℕ)-a^(2:ℕ)*r^(2:ℕ)-3*a^(2:ℕ)*r-r^(2:ℕ))/(2*a^(5:ℕ))*z 6*z 13 +
      ((-2)/(a)*z 8*z 10 +
      z 8*z 12)) +
      (((-3)/(a)*z 8*z 14 +
      -z 9*z 12) +
      ((-3*a^(2:ℕ)-3*r)/(2*a^(2:ℕ))*z 11*z 13 +
      (-5*a^(2:ℕ)-5*r)/(2*a^(2:ℕ))*z 12*z 13)))))

theorem readB0_17 (z : V) :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 0 17) =
      B0_17 a r z := by
  have f := Normal.forcing c.spec a
  rw [as_derivative,radial_second _ _ (along f _) (grade_r _ _),shift_eq c.spec]
  simp only [readR17 c hr,R17,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readL17 c hr]
  simp only [L17,
    show (X (12 : Fin 17) : P) = qx 3 by rfl,dir_b,dir_q,dir_t]
  simp only [readE0_3 c hr,
    readS0_0 c hr,readS0_2 c hr,readS0_3 c hr,readS0_4 c hr,readS0_5 c hr,readS0_6 c hr,readS0_8 c hr,readS0_10 c hr,readS0_12 c hr,readS0_13 c hr,readS0_14 c hr]
  simp [B0_17,rate,
    E0_3,
    S0_0,S0_2,S0_3,S0_4,S0_5,S0_6,S0_8,S0_10,S0_12,S0_13,S0_14]
  have good : Regular a r := regular c hr
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

end
end Ericksen.AppendixJ.Exact
