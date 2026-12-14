import AppendixJ.ExactPolar
import AppendixJ.ExactSpeed0
import AppendixJ.NormalForcing
import AppendixJ.ExactForce8
import AppendixJ.ExactLinear8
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

def B0_8 (a r : ℂ) (z : V) : ℂ :=
      (((((-4*a^(2:ℕ)-4*r)/(a^(2:ℕ))*z 0*z 13 +
      ((-4*a^(2:ℕ)-4*r)/(a)*z 1*z 13 +
      -6*a*z 2*z 12)) +
      (((-a^(2:ℕ)-r)/(a^(2:ℕ))*z 2*z 16 +
      (-2*a^(3:ℕ)-2*a*r)/(r)*z 3*z 4) +
      ((-3*a^(2:ℕ)-3*r)/(a)*z 3*z 6 +
      (4*a^(2:ℕ)*r-2*a^(2:ℕ)+4*r^(2:ℕ)-2*r)/(r)*z 3*z 7))) +
      ((((-2*a^(2:ℕ)-2*r)/(r)*z 3*z 11 +
      (-4*a^(2:ℕ)-4*r)/(a)*z 3*z 14) +
      ((2*a^(4:ℕ)+2*a^(2:ℕ)*r)/(r)*z 4*z 4 +
      (4*a^(2:ℕ)+4*r)*z 4*z 6)) +
      (((-4*a^(3:ℕ)-4*a*r)/(r)*z 4*z 7 +
      (-2*a^(3:ℕ)-2*a*r)/(r)*z 4*z 11) +
      ((-2*a^(3:ℕ)-2*a*r)/(r)*z 4*z 12 +
      (-3*a^(2:ℕ)-3*r)/(2*a)*z 5*z 13)))) +
      (((((a^(2:ℕ)+r)/(a)*z 6*z 7 +
      (-8*a^(2:ℕ)-8*r)/(a^(2:ℕ))*z 6*z 10) +
      ((-2*a^(2:ℕ)-2*r)/(a)*z 6*z 11 +
      (-a^(2:ℕ)-r)/(a)*z 6*z 12)) +
      (((-2*a^(2:ℕ)-2*r)/(a^(2:ℕ))*z 6*z 14 +
      (-2*a^(2:ℕ)-2*r)/(a^(2:ℕ))*z 6*z 15) +
      ((-a^(4:ℕ)-2*a^(2:ℕ)*r-r^(2:ℕ))/(a^(4:ℕ))*z 6*z 16 +
      (-2*a^(2:ℕ)-2*r)/(r)*z 7*z 7))) +
      ((((4*a^(2:ℕ)+4*r)/(a)*z 7*z 10 +
      (-2*a^(2:ℕ)-2*r)/(r)*z 7*z 11) +
      ((-2*a^(2:ℕ)-2*r)/(r)*z 7*z 12 +
      (2*a^(2:ℕ)+2*r)/(a^(2:ℕ))*z 8*z 13)) +
      (((-a^(2:ℕ)-r)/(a^(2:ℕ))*z 9*z 13 +
      (-4*a^(2:ℕ)-4*r)/(a^(2:ℕ))*z 10*z 14) +
      ((-2*a^(2:ℕ)-2*r)/(r)*z 11*z 12 +
      (-a^(4:ℕ)-2*a^(2:ℕ)*r-r^(2:ℕ))/(4*a^(4:ℕ))*z 13*z 13)))))

theorem readB0_8 (z : V) :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 0 8) =
      B0_8 a r z := by
  have f := Normal.forcing c.spec a
  rw [as_derivative,radial_second _ _ (along f _) (grade_r _ _),shift_eq c.spec]
  simp only [readR8 c hr,R8,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readL8 c hr]
  simp only [L8,
    show (X (13 : Fin 17) : P) = qx 4 by rfl,dir_b,dir_q,dir_t]
  simp only [readE0_4 c hr,
    readS0_0 c hr,readS0_2 c hr,readS0_3 c hr,readS0_4 c hr,readS0_6 c hr,readS0_7 c hr,readS0_8 c hr,readS0_10 c hr,readS0_11 c hr,readS0_13 c hr,readS0_14 c hr]
  simp [B0_8,rate,
    E0_4,
    S0_0,S0_2,S0_3,S0_4,S0_6,S0_7,S0_8,S0_10,S0_11,S0_13,S0_14]
  have good : Regular a r := regular c hr
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

end
end Ericksen.AppendixJ.Exact
