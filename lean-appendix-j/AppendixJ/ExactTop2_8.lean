import AppendixJ.ExactPolar
import AppendixJ.ExactSpeed2
import AppendixJ.NormalForcing
import AppendixJ.ExactForce8
import AppendixJ.ExactLinear8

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

def B2_8 (a r : ℂ) (z : V) : ℂ :=
      (((((-a^(2:ℕ)-r)/(a^(2:ℕ))*z 0*z 16 +
      (a^(4:ℕ)+a^(2:ℕ)*r+a^(2:ℕ)+r)/(a^(2:ℕ))*z 2*z 13) +
      ((-a^(2:ℕ)-r)/(a)*z 3*z 13 +
      (2*a^(5:ℕ)+2*a^(3:ℕ)*r+2*a^(3:ℕ)+2*a*r)/(r)*z 4*z 5)) +
      (((-2*a^(4:ℕ)-2*a^(2:ℕ)*r-2*a^(2:ℕ)-2*r)/(r)*z 4*z 8 +
      (a^(4:ℕ)+a^(2:ℕ)*r+a^(2:ℕ)+r)/(a)*z 5*z 6) +
      ((2*a^(4:ℕ)+2*a^(2:ℕ)*r+2*a^(2:ℕ)+2*r)/(r)*z 5*z 7 +
      (2*a^(4:ℕ)+2*a^(2:ℕ)*r+2*a^(2:ℕ)+2*r)/(r)*z 5*z 11))) +
      ((((a^(4:ℕ)+a^(2:ℕ)*r+a^(2:ℕ)+r)/(a^(2:ℕ))*z 6*z 8 +
      (2*a^(2:ℕ)+2*r)/(a^(2:ℕ))*z 6*z 13) +
      ((-2*a^(4:ℕ)-2*a^(2:ℕ)*r-2*a^(2:ℕ)-2*r)/(a*r)*z 7*z 8 +
      (-a^(2:ℕ)-r)/(a)*z 7*z 13)) +
      (((-2*a^(4:ℕ)-2*a^(2:ℕ)*r-2*a^(2:ℕ)-2*r)/(a*r)*z 8*z 11 +
      (a^(2:ℕ)+r)/(2*a^(2:ℕ))*z 8*z 16) +
      ((-3*a^(2:ℕ)-3*r)/(a^(2:ℕ))*z 10*z 13 +
      (a^(2:ℕ)+r)/(2*a^(2:ℕ))*z 13*z 14))))

theorem readB2_8 (z : V) :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 2 8) =
      B2_8 a r z := by
  have f := Normal.forcing c.spec a
  rw [as_derivative,radial_second _ _ (along f _) (grade_r _ _),shift_eq c.spec]
  simp only [readR8 c hr,R8,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readL8 c hr]
  simp only [L8,
    show (X (13 : Fin 17) : P) = qx 4 by rfl,dir_b,dir_q,dir_t]
  simp only [readS2_0 c hr,readS2_2 c hr,readS2_3 c hr,readS2_4 c hr,readS2_6 c hr,readS2_7 c hr,readS2_8 c hr,readS2_10 c hr,readS2_11 c hr,readS2_13 c hr,readS2_14 c hr]
  simp [B2_8,rate,
    S2_0,S2_2,S2_3,S2_4,S2_6,S2_7,S2_8,S2_10,S2_11,S2_13,S2_14,
    second,restore,zeroTail]
  have good : Regular a r := regular c hr
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

end
end Ericksen.AppendixJ.Exact
