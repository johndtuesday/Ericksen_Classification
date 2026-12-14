import AppendixJ.ExactPolar
import AppendixJ.ExactSpeed0
import AppendixJ.NormalForcing
import AppendixJ.ExactCondition0
import AppendixJ.MinusRadial
import AppendixJ.ExactDifferential0
import AppendixJ.ExactBrackets0
import AppendixJ.ExactRestore0
import AppendixJ.ExactEnd0_0
import AppendixJ.ExactEnd0_1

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

def Dv0_0 (a r : ℂ) (z : V) : ℂ :=
      (((((-244*a*z 0*z 3 +
      ((72*a^(2:ℕ))/(r)*z 0*z 4 +
      -316*z 0*z 6)) +
      ((-112*z 0*z 10 +
      -200*a*z 0*z 11) +
      (-96*a*z 0*z 12 +
      4*z 0*z 14))) +
      (((-36*z 0*z 15 +
      (-14*a^(2:ℕ)-14*r)/(a^(2:ℕ))*z 0*z 16) +
      (-244*a^(2:ℕ)*z 1*z 3 +
      (24*a^(3:ℕ))/(r)*z 1*z 4)) +
      ((-364*a*z 1*z 6 +
      (-96*a^(2:ℕ))/(r)*z 1*z 7) +
      (-116*a*z 1*z 10 +
      (-140*a^(2:ℕ)*r-72*a^(2:ℕ))/(r)*z 1*z 11)))) +
      (((-72*a^(2:ℕ)*z 1*z 12 +
      (40*a*z 1*z 14 +
      -36*a*z 1*z 15)) +
      (((-14*a^(2:ℕ)-14*r)/(a)*z 1*z 16 +
      (-8*a^(3:ℕ)-8*a)*z 2*z 5) +
      ((-4*a^(4:ℕ)-8*a^(2:ℕ)*r-10*a^(2:ℕ)-4*r)/(a^(2:ℕ))*z 2*z 13 +
      -104*a^(2:ℕ)*z 3*z 5))) +
      ((((-8*a^(4:ℕ)+68*a^(2:ℕ)-8*r)/(a)*z 3*z 8 +
      -196*a*z 3*z 9) +
      ((-68*a^(2:ℕ)-68*r)/(a)*z 3*z 13 +
      (-8*a^(3:ℕ)*r-4*a^(3:ℕ))/(r)*z 4*z 5)) +
      (((-12*a^(2:ℕ)*r-28*a^(2:ℕ))/(r)*z 4*z 8 +
      (96*a^(2:ℕ))/(r)*z 4*z 9) +
      ((-8*a^(2:ℕ)*r+16*a^(2:ℕ)-8*r^(2:ℕ)+16*r)/(r)*z 4*z 13 +
      -128*a*z 5*z 6))))) +
      (((((8*a^(2:ℕ)*r-8*a^(2:ℕ))/(r)*z 5*z 7 +
      (-40*a*z 5*z 10 +
      (-84*a^(2:ℕ)*r-32*a^(2:ℕ))/(r)*z 5*z 11)) +
      ((-88*a^(2:ℕ)*z 5*z 12 +
      16*a*z 5*z 14) +
      (-20*a*z 5*z 15 +
      (-14*a^(2:ℕ)-14*r)/(a)*z 5*z 16))) +
      ((((-20*a^(4:ℕ)-12*a^(2:ℕ)*r+84*a^(2:ℕ)-20*r)/(a^(2:ℕ))*z 6*z 8 +
      -292*z 6*z 9) +
      ((-76*a^(2:ℕ)-76*r)/(a^(2:ℕ))*z 6*z 13 +
      -8*a*z 7*z 8)) +
      (((-8*a^(2:ℕ)-8*r)/(a)*z 7*z 13 +
      (-8*a^(4:ℕ)+20*a^(2:ℕ)-8*r)/(a^(2:ℕ))*z 8*z 10) +
      (48*a*z 8*z 11 +
      24*a*z 8*z 12)))) +
      (((-24*z 8*z 14 +
      (8*z 8*z 15 +
      (4*a^(2:ℕ)+4*r)/(a^(2:ℕ))*z 8*z 16)) +
      ((-108*z 9*z 10 +
      -80*a*z 9*z 11) +
      (-48*a*z 9*z 12 +
      16*z 9*z 14))) +
      (((-16*z 9*z 15 +
      (-8*a^(2:ℕ)-8*r)/(a^(2:ℕ))*z 9*z 16) +
      ((-22*a^(2:ℕ)-22*r)/(a^(2:ℕ))*z 10*z 13 +
      (-36*a^(2:ℕ)-36*r)/(a)*z 11*z 13)) +
      (((-24*a^(2:ℕ)-24*r)/(a)*z 12*z 13 +
      (4*a^(2:ℕ)+4*r)/(a^(2:ℕ))*z 13*z 14) +
      ((-4*a^(2:ℕ)-4*r)/(a^(2:ℕ))*z 13*z 15 +
      (-2*a^(4:ℕ)-4*a^(2:ℕ)*r-2*r^(2:ℕ))/(a^(4:ℕ))*z 13*z 16))))))

theorem readDv0_0 (z : V) :
    quad a z (spatial (metric s u) 0 (condition s u 0)) =
      Dv0_0 a r z := by
  have f := Normal.forcing c.spec a
  rw [radial_second _ _ (along f _) (grade_first _ _),shift_eq c.spec]
  simp only [readH0 c hr,H0,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readHL0 c hr]
  simp only [HL0,
    show (X (3 : Fin 17) : P) = bx 3 by rfl,
    show (X (4 : Fin 17) : P) = bx 4 by rfl,
    show (X (6 : Fin 17) : P) = bx 6 by rfl,
    show (X (7 : Fin 17) : P) = bx 7 by rfl,
    show (X (10 : Fin 17) : P) = qx 1 by rfl,
    show (X (11 : Fin 17) : P) = qx 2 by rfl,
    show (X (12 : Fin 17) : P) = qx 3 by rfl,
    show (X (14 : Fin 17) : P) = qx 5 by rfl,
    show (X (15 : Fin 17) : P) = tx 0 by rfl,
    show (X (16 : Fin 17) : P) = tx 1 by rfl,dir_b,dir_q,dir_t]
  simp only [readY0_3 c hr,readY0_4 c hr,readY0_6 c hr,readY0_7 c hr,
    readE0_1 c hr,readE0_2 c hr,readE0_3 c hr,readE0_5 c hr,
    readT0_0 c hr,readT0_1 c hr,
    readS0_0 c hr,readS0_1 c hr,readS0_2 c hr,readS0_3 c hr,readS0_4 c hr,readS0_5 c hr,readS0_6 c hr,readS0_7 c hr,readS0_8 c hr,readS0_9 c hr,readS0_10 c hr,readS0_11 c hr,readS0_12 c hr,readS0_13 c hr,readS0_14 c hr,readS0_15 c hr,readS0_16 c hr]
  simp [Dv0_0,rate,
    Y0_3,Y0_4,Y0_6,Y0_7,
    E0_1,E0_2,E0_3,E0_5,
    T0_0,T0_1,
    S0_0,S0_1,S0_2,S0_3,S0_4,S0_5,S0_6,S0_7,S0_8,S0_9,S0_10,S0_11,S0_12,S0_13,S0_14,S0_15,S0_16]
  have good : Regular a r := regular c hr
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

end
end Ericksen.AppendixJ.Exact
