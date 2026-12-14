import AppendixJ.ExactPolar
import AppendixJ.ExactSpeed2
import AppendixJ.NormalForcing
import AppendixJ.ExactForce26
import AppendixJ.ExactLinear26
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

def B2_26 (a r : ℂ) (z : V) : ℂ :=
      ((((((2*a^(3:ℕ)+2*a)*z 0*z 5 +
      (a^(2:ℕ)+1)*z 0*z 8) +
      ((a^(4:ℕ)+a^(2:ℕ)*r+a^(2:ℕ)+r)/(2*a^(2:ℕ))*z 0*z 13 +
      (-2*a^(4:ℕ)-2*a^(2:ℕ))*z 1*z 5)) +
      (((a^(3:ℕ)+a)*z 1*z 8 +
      (a^(4:ℕ)+a^(2:ℕ)*r+a^(2:ℕ)+r)/(2*a)*z 1*z 13) +
      ((a^(4:ℕ)*r-a^(4:ℕ)+a^(2:ℕ)*r-a^(2:ℕ))/(4*(a^(2:ℕ)+r))*z 2*z 2 +
      ((a^(3:ℕ)+a)*z 2*z 3 +
      (a^(4:ℕ)+a^(2:ℕ))/(2)*z 2*z 4)))) +
      ((((a^(2:ℕ)+1)/(2)*z 2*z 6 +
      (a^(3:ℕ)+a)*z 2*z 7) +
      ((a^(2:ℕ)+1)*z 2*z 10 +
      ((1-r)/(2)*z 2*z 16 +
      -2*a^(2:ℕ)*z 3*z 3))) +
      ((-4*a^(3:ℕ)*z 3*z 4 +
      2*a*r*z 3*z 6) +
      (2*a^(2:ℕ)*z 3*z 7 +
      (-2*a^(2:ℕ)*z 3*z 11 +
      -5*a^(2:ℕ)*z 3*z 12))))) +
      (((((a^(6:ℕ)+a^(4:ℕ)*r+9*a^(4:ℕ)+a^(2:ℕ)*r)/(4*r)*z 4*z 4 +
      -6*a^(2:ℕ)*z 4*z 6) +
      (2*a^(3:ℕ)*z 4*z 7 +
      (-2*a^(2:ℕ)*z 4*z 10 +
      -2*a^(2:ℕ)*z 4*z 14))) +
      (((-a^(2:ℕ)-r)/(2)*z 4*z 16 +
      (a^(4:ℕ)+a^(2:ℕ))*z 5*z 5) +
      ((-a^(3:ℕ)-a)*z 5*z 8 +
      ((-a*r-a)*z 5*z 13 +
      (-a^(4:ℕ)+15*a^(2:ℕ)*r-a^(2:ℕ)-r)/(4*a^(2:ℕ))*z 6*z 6)))) +
      ((((-a^(4:ℕ)+a^(2:ℕ)*r-a^(2:ℕ)-r)/(a^(2:ℕ))*z 6*z 10 +
      -a*z 6*z 12) +
      ((-2*a^(2:ℕ)-2*r)/(a^(2:ℕ))*z 6*z 16 +
      (2*a^(2:ℕ)*z 7*z 11 +
      (-a^(2:ℕ)-1)*z 8*z 8))) +
      (((a^(2:ℕ)+1)*z 8*z 9 +
      (2*a^(4:ℕ)+a^(2:ℕ)*r+2*a^(2:ℕ)+2*r)/(a^(2:ℕ))*z 8*z 13) +
      (2*a^(2:ℕ)*z 11*z 12 +
      ((-a^(2:ℕ)*r-4*a^(2:ℕ)-r^(2:ℕ)-4*r)/(2*a^(2:ℕ))*z 13*z 13 +
      -3*z 14*z 14))))))

theorem readB2_26 (z : V) :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 2 26) =
      B2_26 a r z := by
  have f := Normal.forcing c.spec a
  rw [as_derivative,radial_second _ _ (along f _) (grade_r _ _),shift_eq c.spec]
  simp only [readR26 c hr,R26,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readL26 c hr]
  simp only [L26,
    show (X (12 : Fin 17) : P) = qx 3 by rfl,dir_b,dir_q,dir_t]
  simp only [readE2_3 c hr,
    readS2_1 c hr,readS2_2 c hr,readS2_4 c hr,readS2_5 c hr,readS2_6 c hr,readS2_7 c hr,readS2_8 c hr,readS2_11 c hr,readS2_12 c hr,readS2_13 c hr,readS2_14 c hr]
  simp [B2_26,rate,
    E2_3,
    S2_1,S2_2,S2_4,S2_5,S2_6,S2_7,S2_8,S2_11,S2_12,S2_13,S2_14]
  have good : Regular a r := regular c hr
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

end
end Ericksen.AppendixJ.Exact
