import AppendixJ.ExactPolar
import AppendixJ.ExactSpeed0
import AppendixJ.NormalForcing
import AppendixJ.ExactForce26
import AppendixJ.ExactLinear26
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

def B0_26 (a r : ℂ) (z : V) : ℂ :=
      ((((z 0*z 14 +
      2*a^(2:ℕ)*z 1*z 12) +
      (a*z 1*z 14 +
      ((1-r)/(2)*z 2*z 13 +
      a*z 3*z 8))) +
      (((a^(2:ℕ)+r)/(a)*z 3*z 13 +
      (-2*a^(3:ℕ)*z 4*z 5 +
      -a^(2:ℕ)*z 4*z 8)) +
      (-3*a*z 5*z 6 +
      (a^(2:ℕ)*z 5*z 7 +
      a^(2:ℕ)*z 5*z 11)))) +
      (((3*a^(2:ℕ)*z 5*z 12 +
      -3*a*z 5*z 14) +
      (-z 6*z 8 +
      ((-13*a^(2:ℕ)-13*r)/(2*a^(2:ℕ))*z 6*z 13 +
      a*z 7*z 8))) +
      ((z 8*z 10 +
      (a*z 8*z 11 +
      -3*a*z 8*z 12)) +
      ((-3*a^(2:ℕ)-3*r)/(2*a^(2:ℕ))*z 8*z 16 +
      ((a^(2:ℕ)+r)/(a^(2:ℕ))*z 10*z 13 +
      (-3*a^(2:ℕ)-3*r)/(2*a^(2:ℕ))*z 13*z 14)))))

theorem readB0_26 (z : V) :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 0 26) =
      B0_26 a r z := by
  have f := Normal.forcing c.spec a
  rw [as_derivative,radial_second _ _ (along f _) (grade_r _ _),shift_eq c.spec]
  simp only [readR26 c hr,R26,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readL26 c hr]
  simp only [L26,
    show (X (12 : Fin 17) : P) = qx 3 by rfl,dir_b,dir_q,dir_t]
  simp only [readE0_3 c hr,
    readS0_1 c hr,readS0_2 c hr,readS0_4 c hr,readS0_5 c hr,readS0_6 c hr,readS0_7 c hr,readS0_8 c hr,readS0_11 c hr,readS0_12 c hr,readS0_13 c hr,readS0_14 c hr]
  simp [B0_26,rate,
    E0_3,
    S0_1,S0_2,S0_4,S0_5,S0_6,S0_7,S0_8,S0_11,S0_12,S0_13,S0_14]
  have good : Regular a r := regular c hr
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

end
end Ericksen.AppendixJ.Exact
