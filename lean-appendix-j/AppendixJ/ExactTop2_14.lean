import AppendixJ.ExactPolar
import AppendixJ.ExactSpeed2
import AppendixJ.NormalForcing
import AppendixJ.ExactForce14
import AppendixJ.ExactLinear14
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

def B2_14 (a r : ℂ) (z : V) : ℂ :=
      ((((((a^(2:ℕ)+1)/(a)*z 0*z 5 +
      (2*a^(2:ℕ)+2)/(a^(2:ℕ))*z 0*z 8) +
      ((a^(4:ℕ)+a^(2:ℕ)*r+a^(2:ℕ)+r)/(2*a^(4:ℕ))*z 0*z 13 +
      (a^(2:ℕ)+1)*z 1*z 5)) +
      (((-2*a^(2:ℕ)-2)/(a)*z 1*z 8 +
      (a^(4:ℕ)+a^(2:ℕ)*r+a^(2:ℕ)+r)/(2*a^(3:ℕ))*z 1*z 13) +
      ((-a^(2:ℕ)*r+a^(2:ℕ)-r+1)/(4*(a^(2:ℕ)+r))*z 2*z 2 +
      ((-a^(2:ℕ)-1)/(a)*z 2*z 3 +
      (-a^(2:ℕ)-1)/(2)*z 2*z 4)))) +
      ((((-a^(2:ℕ)-1)/(2*a^(2:ℕ))*z 2*z 6 +
      (-a^(2:ℕ)-1)/(a)*z 2*z 7) +
      ((-a^(2:ℕ)-1)/(a)*z 2*z 11 +
      ((2*a)/(a^(2:ℕ)+r)*z 2*z 12 +
      (1-r)/(2*a^(2:ℕ))*z 2*z 16))) +
      ((2*z 3*z 3 +
      (a^(4:ℕ)+a^(2:ℕ)*r+3*a^(2:ℕ)+r)/(a^(3:ℕ))*z 3*z 6) +
      (2*z 3*z 7 +
      ((4)/(a)*z 3*z 10 +
      (-a^(4:ℕ)-a^(2:ℕ)*r+7*a^(2:ℕ)-r)/(4*r)*z 4*z 4))))) +
      ((((-6*z 4*z 6 +
      (-a^(4:ℕ)-a^(2:ℕ)*r+a^(2:ℕ)-r)/(a*r)*z 4*z 7) +
      ((-a^(4:ℕ)-a^(2:ℕ)*r+a^(2:ℕ)-r)/(a*r)*z 4*z 11 +
      (z 4*z 14 +
      (-2*a^(2:ℕ)-2*r)/(a^(2:ℕ))*z 4*z 16))) +
      (((-2*a^(2:ℕ)-2)/(a)*z 5*z 8 +
      (a^(2:ℕ)+1)/(a)*z 5*z 9) +
      ((-3*a^(4:ℕ)-3*a^(2:ℕ)*r-3*a^(2:ℕ)-3*r)/(2*a^(3:ℕ))*z 5*z 13 +
      ((a^(4:ℕ)+9*a^(2:ℕ)*r+a^(2:ℕ)+r)/(4*a^(4:ℕ))*z 6*z 6 +
      (-4)/(a)*z 6*z 7)))) +
      ((((-4)/(a)*z 6*z 11 +
      (-a^(2:ℕ)-r)/(2*a^(4:ℕ))*z 6*z 16) +
      (-2*z 7*z 7 +
      ((-2)/(a)*z 7*z 10 +
      (5)/(a)*z 7*z 14))) +
      (((a^(2:ℕ)+1)/(a^(2:ℕ))*z 8*z 8 +
      (r+1)/(a^(2:ℕ))*z 8*z 13) +
      ((-2)/(a^(2:ℕ))*z 10*z 14 +
      (-3*z 12*z 12 +
      (-4*a^(2:ℕ)*r-a^(2:ℕ)-4*r^(2:ℕ)-r)/(2*a^(4:ℕ))*z 13*z 13))))))

theorem readB2_14 (z : V) :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 2 14) =
      B2_14 a r z := by
  have f := Normal.forcing c.spec a
  rw [as_derivative,radial_second _ _ (along f _) (grade_r _ _),shift_eq c.spec]
  simp only [readR14 c hr,R14,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readL14 c hr]
  simp only [L14,
    show (X (14 : Fin 17) : P) = qx 5 by rfl,dir_b,dir_q,dir_t]
  simp only [readE2_5 c hr,
    readS2_0 c hr,readS2_2 c hr,readS2_3 c hr,readS2_4 c hr,readS2_5 c hr,readS2_6 c hr,readS2_8 c hr,readS2_10 c hr,readS2_12 c hr,readS2_13 c hr,readS2_14 c hr]
  simp [B2_14,rate,
    E2_5,
    S2_0,S2_2,S2_3,S2_4,S2_5,S2_6,S2_8,S2_10,S2_12,S2_13,S2_14]
  have good : Regular a r := regular c hr
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

end
end Ericksen.AppendixJ.Exact
