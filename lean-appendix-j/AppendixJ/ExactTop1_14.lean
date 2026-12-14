import AppendixJ.ExactPolar
import AppendixJ.ExactSpeed1
import AppendixJ.NormalForcing
import AppendixJ.ExactForce14
import AppendixJ.ExactLinear14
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

def B1_14 (a r : ℂ) (z : V) : ℂ :=
      ((((z 0*z 12 +
      (2)/(a)*z 0*z 14) +
      (a*z 1*z 12 +
      ((r-1)/(2*a)*z 2*z 13 +
      a*z 3*z 5))) +
      ((3*z 3*z 8 +
      (-a^(2:ℕ)*z 4*z 5 +
      (-3*a*r+2*a)/(r)*z 4*z 8)) +
      ((13*a^(2:ℕ)+13*r)/(2*a)*z 4*z 13 +
      (-z 5*z 6 +
      a*z 5*z 7)))) +
      (((z 5*z 10 +
      (a*z 5*z 11 +
      3*z 5*z 14)) +
      ((-3*a^(2:ℕ)-3*r)/(2*a^(2:ℕ))*z 5*z 16 +
      ((2)/(r)*z 7*z 8 +
      (-a^(2:ℕ)-r)/(a^(2:ℕ))*z 7*z 13))) +
      (((3)/(a)*z 8*z 10 +
      ((2)/(r)*z 8*z 11 +
      3*z 8*z 12)) +
      ((-3)/(a)*z 8*z 14 +
      ((-a^(2:ℕ)-r)/(a^(2:ℕ))*z 11*z 13 +
      (-3*a^(2:ℕ)-3*r)/(2*a^(2:ℕ))*z 12*z 13)))))

theorem readB1_14 (z : V) :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 1 14) =
      B1_14 a r z := by
  have f := Normal.forcing c.spec a
  rw [as_derivative,radial_second _ _ (along f _) (grade_r _ _),shift_eq c.spec]
  simp only [readR14 c hr,R14,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readL14 c hr]
  simp only [L14,
    show (X (14 : Fin 17) : P) = qx 5 by rfl,dir_b,dir_q,dir_t]
  simp only [readE1_5 c hr,
    readS1_0 c hr,readS1_2 c hr,readS1_3 c hr,readS1_4 c hr,readS1_5 c hr,readS1_6 c hr,readS1_8 c hr,readS1_10 c hr,readS1_12 c hr,readS1_13 c hr,readS1_14 c hr]
  simp [B1_14,rate,
    E1_5,
    S1_0,S1_2,S1_3,S1_4,S1_5,S1_6,S1_8,S1_10,S1_12,S1_13,S1_14]
  have good : Regular a r := regular c hr
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

end
end Ericksen.AppendixJ.Exact
