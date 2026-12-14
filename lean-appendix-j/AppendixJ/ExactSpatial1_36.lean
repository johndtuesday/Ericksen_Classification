import AppendixJ.ExactPolar
import AppendixJ.ExactSpeed1
import AppendixJ.NormalForcing
import AppendixJ.ExactCondition36
import AppendixJ.MinusRadial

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

def Dv1_36 (a r : ℂ) (z : V) : ℂ :=
      ((((((-12*r)/(a)*z 0*z 13 +
      (-12*r*z 1*z 13 +
      (-4*a^(2:ℕ)*r)/(a^(2:ℕ)+r)*z 2*z 12)) +
      ((-4*a*r)/(a^(2:ℕ)+r)*z 2*z 14 +
      ((r)/(a)*z 2*z 16 +
      12*a*r*z 3*z 3))) +
      ((8*a^(2:ℕ)*z 3*z 4 +
      ((16*a*r+12*a)*z 3*z 7 +
      (56*r-2)*z 3*z 10)) +
      (18*a*z 3*z 11 +
      (-4*a*r*z 3*z 12 +
      (2-14*r)*z 3*z 14)))) +
      (((2*z 3*z 15 +
      ((24*a^(3:ℕ)*r-4*a^(3:ℕ))/(r)*z 4*z 4 +
      56*a*z 4*z 6)) +
      ((-24*a^(2:ℕ)*r-4*a^(2:ℕ))/(r)*z 4*z 7 +
      (-18*a*z 4*z 10 +
      (-66*a^(2:ℕ)*r-4*a^(2:ℕ))/(r)*z 4*z 11))) +
      ((-32*a^(2:ℕ)*z 4*z 12 +
      (32*a*z 4*z 14 +
      -34*a*z 4*z 15)) +
      ((-6*a^(2:ℕ)-6*r)/(a)*z 4*z 16 +
      (-2*r*z 5*z 13 +
      (-60*r)/(a)*z 6*z 6))))) +
      (((((16*r+60)*z 6*z 7 +
      ((38*r)/(a)*z 6*z 10 +
      (60-18*r)*z 6*z 11)) +
      (-16*r*z 6*z 12 +
      ((-8*r)/(a)*z 6*z 14 +
      (-6*r)/(a)*z 6*z 15))) +
      (((-3*a^(2:ℕ)*r-3*r^(2:ℕ))/(a^(3:ℕ))*z 6*z 16 +
      ((16*r+20)*z 7*z 10 +
      -6*z 7*z 14)) +
      (4*z 7*z 15 +
      ((4*a^(2:ℕ)+4*r)/(a^(2:ℕ))*z 7*z 16 +
      (10*r)/(a)*z 8*z 13)))) +
      ((((-12*r)/(a)*z 9*z 13 +
      ((44*r)/(a)*z 10*z 10 +
      18*z 10*z 11)) +
      ((-4*r-4)*z 10*z 12 +
      ((-14*r)/(a)*z 10*z 14 +
      6*a*z 11*z 11))) +
      ((12*a*z 11*z 12 +
      (-4*z 11*z 14 +
      6*z 11*z 15)) +
      (((4*a^(2:ℕ)+4*r)/(a^(2:ℕ))*z 11*z 16 +
      4*z 12*z 14) +
      (4*z 12*z 15 +
      (-a^(2:ℕ)*r-r^(2:ℕ))/(2*a^(3:ℕ))*z 13*z 13))))))

theorem readDv1_36 (z : V) :
    quad a z (spatial (metric s u) 1 (condition s u 36)) =
      Dv1_36 a r z := by
  have f := Normal.forcing c.spec a
  rw [radial_second _ _ (along f _) (grade36 _ _),shift_eq c.spec]
  simp only [readH36 c hr,H36,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [(flat36 c.spec a).2,add_zero]
  simp only [readS1_0 c hr,readS1_1 c hr,readS1_2 c hr,readS1_3 c hr,readS1_4 c hr,readS1_5 c hr,readS1_6 c hr,readS1_7 c hr,readS1_8 c hr,readS1_9 c hr,readS1_10 c hr,readS1_11 c hr,readS1_12 c hr,readS1_13 c hr,readS1_14 c hr,readS1_15 c hr,readS1_16 c hr]
  simp [Dv1_36,rate,
    S1_0,S1_1,S1_2,S1_3,S1_4,S1_5,S1_6,S1_7,S1_8,S1_9,S1_10,S1_11,S1_12,S1_13,S1_14,S1_15,S1_16]
  have good : Regular a r := regular c hr
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

end
end Ericksen.AppendixJ.Exact
