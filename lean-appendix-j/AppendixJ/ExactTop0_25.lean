import AppendixJ.ExactPolar
import AppendixJ.ExactSpeed0
import AppendixJ.NormalForcing
import AppendixJ.ExactForce25
import AppendixJ.ExactLinear25
import AppendixJ.ExactBrackets0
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

def B0_25 (a r : ℂ) (z : V) : ℂ :=
      ((((((-3*a^(2:ℕ)-3)*z 0*z 5 +
      (-a^(2:ℕ)-1)/(a)*z 0*z 8) +
      ((-2*a^(3:ℕ)-2*a)*z 1*z 5 +
      ((5*a^(2:ℕ)+5)*z 1*z 8 +
      (-2*a^(4:ℕ)-2*a^(2:ℕ)*r+4*a^(2:ℕ)-2*r)/(a^(2:ℕ))*z 1*z 13))) +
      (((a^(3:ℕ)*r+a*r)/(4*(a^(2:ℕ)+r))*z 2*z 2 +
      (2*a^(2:ℕ)+2)*z 2*z 3) +
      ((a^(3:ℕ)+a)/(2)*z 2*z 4 +
      ((2*a^(2:ℕ)+2)*z 2*z 7 +
      (2*a^(2:ℕ)+2)*z 2*z 11)))) +
      ((((-a^(4:ℕ)-a^(2:ℕ)*r+3*a^(2:ℕ)-r)/(a^(2:ℕ)+r)*z 2*z 12 +
      4*a*z 3*z 3) +
      (a^(2:ℕ)*z 3*z 4 +
      ((-2*a^(4:ℕ)-13*a^(2:ℕ)*r+3*a^(2:ℕ)-2*r)/(a^(2:ℕ))*z 3*z 6 +
      2*a*z 3*z 7))) +
      ((2*a*z 3*z 11 +
      (5*z 3*z 14 +
      (a^(5:ℕ)+a^(3:ℕ)*r-4*a^(3:ℕ)+a*r)/(4*r)*z 4*z 4)) +
      ((33*a)/(2)*z 4*z 6 +
      ((2*a^(4:ℕ)-6*a^(2:ℕ)*r+a^(2:ℕ)+2*r)/(r)*z 4*z 7 +
      -3*a*z 4*z 10))))) +
      (((((2*a^(4:ℕ)+2*a^(2:ℕ)*r+a^(2:ℕ)+2*r)/(r)*z 4*z 11 +
      5*a*z 4*z 14) +
      ((a^(3:ℕ)+a)*z 5*z 5 +
      ((4*a^(2:ℕ)+4)*z 5*z 8 +
      (-4*a^(2:ℕ)-4)*z 5*z 9))) +
      ((z 5*z 13 +
      ((-89*r)/(4*a)*z 6*z 6 +
      20*z 6*z 7)) +
      ((-11*r)/(a)*z 6*z 10 +
      (15*z 6*z 11 +
      -z 6*z 12)))) +
      (((2*a*z 7*z 7 +
      10*z 7*z 10) +
      (4*a*z 7*z 11 +
      (-a*z 7*z 12 +
      -4*z 7*z 14))) +
      ((4*z 7*z 15 +
      ((-a^(2:ℕ)-r)/(2*a^(2:ℕ))*z 7*z 16 +
      (2*a^(2:ℕ)+2)/(a)*z 8*z 8)) +
      ((-a^(2:ℕ)-1)/(a)*z 8*z 9 +
      (-2*z 10*z 11 +
      5*z 11*z 14))))))

theorem readB0_25 (z : V) :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 0 25) =
      B0_25 a r z := by
  have f := Normal.forcing c.spec a
  rw [as_derivative,radial_second _ _ (along f _) (grade_r _ _),shift_eq c.spec]
  simp only [readR25 c hr,R25,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readL25 c hr]
  simp only [L25,
    show (X (8 : Fin 17) : P) = bx 8 by rfl,
    show (X (13 : Fin 17) : P) = qx 4 by rfl,dir_b,dir_q,dir_t]
  simp only [readY0_8 c hr,
    readE0_4 c hr,
    readS0_0 c hr,readS0_1 c hr,readS0_2 c hr,readS0_3 c hr,readS0_4 c hr,readS0_5 c hr,readS0_6 c hr,readS0_7 c hr,readS0_8 c hr,readS0_9 c hr,readS0_10 c hr,readS0_11 c hr,readS0_13 c hr,readS0_14 c hr]
  simp [B0_25,rate,
    Y0_8,
    E0_4,
    S0_0,S0_1,S0_2,S0_3,S0_4,S0_5,S0_6,S0_7,S0_8,S0_9,S0_10,S0_11,S0_13,S0_14]
  have good : Regular a r := regular c hr
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

end
end Ericksen.AppendixJ.Exact
