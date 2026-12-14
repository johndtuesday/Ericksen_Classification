import AppendixJ.ExactPolar
import AppendixJ.ExactSpeed0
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

def Dv0_36 (a r : ℂ) (z : V) : ℂ :=
      ((((((12*r)/(a^(2:ℕ))*z 0*z 13 +
      ((12*r)/(a)*z 1*z 13 +
      (4*a*r)/(a^(2:ℕ)+r)*z 2*z 12)) +
      ((4*r)/(a^(2:ℕ)+r)*z 2*z 14 +
      ((r)/(a^(2:ℕ))*z 2*z 16 +
      -8*r*z 3*z 3))) +
      (((24*a*r+8*a)*z 3*z 4 +
      ((16*r)/(a)*z 3*z 6 +
      (8-16*r)*z 3*z 7)) +
      (((-52*r)/(a)*z 3*z 10 +
      (8-28*r)*z 3*z 11) +
      (-2*r*z 3*z 12 +
      (24*r)/(a)*z 3*z 14)))) +
      ((((-16*r)/(a)*z 3*z 15 +
      (-32*a^(2:ℕ)*z 4*z 4 +
      24*r*z 4*z 6)) +
      ((16*a*z 4*z 7 +
      (24*r+40)*z 4*z 10) +
      (48*a*z 4*z 11 +
      10*a*z 4*z 12))) +
      ((-12*z 4*z 14 +
      (32*z 4*z 15 +
      (2*a^(2:ℕ)+2*r)/(a^(2:ℕ))*z 4*z 16)) +
      (((-2*r)/(a)*z 5*z 13 +
      (72*r)/(a^(2:ℕ))*z 6*z 6) +
      ((-16*r)/(a)*z 6*z 7 +
      (-28*r)/(a^(2:ℕ))*z 6*z 10))))) +
      (((((-4*r)/(a)*z 6*z 11 +
      ((10*r)/(a)*z 6*z 12 +
      (20*r)/(a^(2:ℕ))*z 6*z 14)) +
      ((-8*r)/(a^(2:ℕ))*z 6*z 15 +
      ((3*a^(2:ℕ)*r+3*r^(2:ℕ))/(a^(4:ℕ))*z 6*z 16 +
      (-14*r)/(a)*z 7*z 10))) +
      (((8-6*r)*z 7*z 11 +
      ((6-4*r)*z 7*z 12 +
      (2*r+4)/(a)*z 7*z 14)) +
      (((-2*r)/(a)*z 7*z 15 +
      (-a^(2:ℕ)*r-r^(2:ℕ))/(a^(3:ℕ))*z 7*z 16) +
      ((-6*r)/(a^(2:ℕ))*z 8*z 13 +
      (12*r)/(a^(2:ℕ))*z 9*z 13)))) +
      ((((-38*r)/(a^(2:ℕ))*z 10*z 10 +
      ((-46*r)/(a)*z 10*z 11 +
      (-14*r)/(a)*z 10*z 12)) +
      (((26*r)/(a^(2:ℕ))*z 10*z 14 +
      (-22*r)/(a^(2:ℕ))*z 10*z 15) +
      ((-3*a^(2:ℕ)*r-3*r^(2:ℕ))/(a^(4:ℕ))*z 10*z 16 +
      8*z 11*z 11))) +
      ((6*z 11*z 12 +
      ((12*r+4)/(a)*z 11*z 14 +
      (8*r)/(a)*z 12*z 14)) +
      (((-3*a^(2:ℕ)*r-3*r^(2:ℕ))/(2*a^(4:ℕ))*z 13*z 13 +
      (-4*r)/(a^(2:ℕ))*z 14*z 14) +
      ((4*r)/(a^(2:ℕ))*z 14*z 15 +
      (2*a^(2:ℕ)*r+2*r^(2:ℕ))/(a^(4:ℕ))*z 14*z 16))))))

theorem readDv0_36 (z : V) :
    quad a z (spatial (metric s u) 0 (condition s u 36)) =
      Dv0_36 a r z := by
  have f := Normal.forcing c.spec a
  rw [radial_second _ _ (along f _) (grade36 _ _),shift_eq c.spec]
  simp only [readH36 c hr,H36,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [(flat36 c.spec a).2,add_zero]
  simp only [readS0_0 c hr,readS0_1 c hr,readS0_2 c hr,readS0_3 c hr,readS0_4 c hr,readS0_5 c hr,readS0_6 c hr,readS0_7 c hr,readS0_8 c hr,readS0_9 c hr,readS0_10 c hr,readS0_11 c hr,readS0_12 c hr,readS0_13 c hr,readS0_14 c hr,readS0_15 c hr,readS0_16 c hr]
  simp [Dv0_36,rate,
    S0_0,S0_1,S0_2,S0_3,S0_4,S0_5,S0_6,S0_7,S0_8,S0_9,S0_10,S0_11,S0_12,S0_13,S0_14,S0_15,S0_16]
  have good : Regular a r := regular c hr
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

end
end Ericksen.AppendixJ.Exact
