import AppendixJ.ExactPolar
import AppendixJ.ExactSpeed2
import AppendixJ.NormalForcing
import AppendixJ.ExactCondition44
import AppendixJ.MinusRadial
import AppendixJ.ExactDifferential44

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

def Dv2_44 (a r : ℂ) (z : V) : ℂ :=
      ((((((-8*a^(3:ℕ)-8*a)*z 0*z 12 +
      (-8*a^(2:ℕ)-8)*z 0*z 14) +
      ((-a^(4:ℕ)-a^(2:ℕ)*r-a^(2:ℕ)-r)/(a^(2:ℕ))*z 0*z 16 +
      (-a^(4:ℕ)-a^(2:ℕ)*r-a^(2:ℕ)-r)/(a)*z 1*z 16)) +
      (((2*a^(5:ℕ)+4*a^(3:ℕ)+2*a)*z 2*z 5 +
      (2*a^(4:ℕ)+4*a^(2:ℕ)+2)*z 2*z 8) +
      ((a^(6:ℕ)-3*a^(4:ℕ)*r+3*a^(4:ℕ)-2*a^(2:ℕ)*r+2*a^(2:ℕ)+r)/(a^(2:ℕ))*z 2*z 13 +
      ((4*a^(4:ℕ)+4*a^(2:ℕ))*z 3*z 5 +
      (-2*a^(3:ℕ)-2*a)*z 3*z 8)))) +
      ((((-3*a^(4:ℕ)-3*a^(2:ℕ)*r+3*a^(2:ℕ)-3*r)/(a)*z 3*z 13 +
      (2*a^(7:ℕ)+4*a^(5:ℕ)*r+6*a^(3:ℕ)*r-2*a^(3:ℕ)+2*a*r)/(r)*z 4*z 5) +
      ((-2*a^(6:ℕ)-8*a^(4:ℕ)-2*a^(2:ℕ)*r-6*a^(2:ℕ)-2*r)/(r)*z 4*z 8 +
      ((-5*a^(4:ℕ)*r+2*a^(4:ℕ)-5*a^(2:ℕ)*r^(2:ℕ)+21*a^(2:ℕ)*r+2*a^(2:ℕ)-5*r^(2:ℕ)+2*r)/(r)*z 4*z 13 +
      (-10*a^(3:ℕ)-10*a)*z 5*z 6))) +
      (((2*a^(6:ℕ)-20*a^(4:ℕ)*r-18*a^(2:ℕ)*r-2*a^(2:ℕ)+2*r)/(r)*z 5*z 7 +
      (-28*a^(3:ℕ)-28*a)*z 5*z 10) +
      ((2*a^(6:ℕ)+4*a^(4:ℕ)*r+6*a^(2:ℕ)*r-2*a^(2:ℕ)+2*r)/(r)*z 5*z 11 +
      ((12*a^(3:ℕ)+12*a)*z 5*z 14 +
      (-4*a^(3:ℕ)-4*a)*z 5*z 15))))) +
      (((((-a^(4:ℕ)-r)/(a)*z 5*z 16 +
      (-4*a^(6:ℕ)-4*a^(4:ℕ)*r-24*a^(4:ℕ)-8*a^(2:ℕ)*r-20*a^(2:ℕ)-4*r)/(a^(2:ℕ))*z 6*z 8) +
      ((-7*a^(4:ℕ)-17*a^(2:ℕ)*r-11*a^(2:ℕ)-7*r)/(a^(2:ℕ))*z 6*z 13 +
      ((-2*a^(6:ℕ)-24*a^(4:ℕ)*r-8*a^(4:ℕ)-26*a^(2:ℕ)*r-6*a^(2:ℕ)-2*r)/(a*r)*z 7*z 8 +
      (7*a^(4:ℕ)*r+2*a^(4:ℕ)+7*a^(2:ℕ)*r^(2:ℕ)+13*a^(2:ℕ)*r+2*a^(2:ℕ)+7*r^(2:ℕ)+2*r)/(a*r)*z 7*z 13))) +
      (((-34*a^(2:ℕ)-34)*z 8*z 10 +
      (-2*a^(6:ℕ)-8*a^(4:ℕ)-2*a^(2:ℕ)*r-6*a^(2:ℕ)-2*r)/(a*r)*z 8*z 11) +
      ((8*a^(3:ℕ)+8*a)*z 8*z 12 +
      ((12*a^(2:ℕ)+12)*z 8*z 14 +
      (-4*a^(2:ℕ)-4)*z 8*z 15)))) +
      ((((-3*a^(4:ℕ)-2*a^(2:ℕ)*r-3*a^(2:ℕ)-3*r)/(a^(2:ℕ))*z 8*z 16 +
      (-4*a^(3:ℕ)-4*a)*z 9*z 12) +
      ((-4*a^(2:ℕ)-4)*z 9*z 14 +
      ((a^(4:ℕ)+a^(2:ℕ)*r+a^(2:ℕ)+r)/(a^(2:ℕ))*z 9*z 16 +
      (3*a^(4:ℕ)+3*a^(2:ℕ)*r+a^(2:ℕ)+3*r)/(a^(2:ℕ))*z 10*z 13))) +
      (((a^(4:ℕ)*r+2*a^(4:ℕ)+a^(2:ℕ)*r^(2:ℕ)+11*a^(2:ℕ)*r+2*a^(2:ℕ)+r^(2:ℕ)+2*r)/(a*r)*z 11*z 13 +
      (-a^(4:ℕ)+2*a^(2:ℕ)*r+2*a^(2:ℕ)-r)/(a)*z 12*z 13) +
      ((-12*a^(4:ℕ)-9*a^(2:ℕ)*r-12*a^(2:ℕ)-12*r)/(a^(2:ℕ))*z 13*z 14 +
      (-2*z 13*z 15 +
      (3*a^(2:ℕ)*r+13*a^(2:ℕ)+3*r^(2:ℕ)+13*r)/(2*a^(2:ℕ))*z 13*z 16))))))

theorem readDv2_44 (z : V) :
    quad a z (spatial (metric s u) 2 (condition s u 44)) =
      Dv2_44 a r z := by
  have f := Normal.forcing c.spec a
  rw [radial_second _ _ (along f _) (grade44 _ _),shift_eq c.spec]
  simp only [readH44 c hr,H44,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readHL44 c hr]
  simp only [HL44,
    show (X (13 : Fin 17) : P) = qx 4 by rfl,dir_b,dir_q,dir_t]
  simp only [readS2_0 c hr,readS2_1 c hr,readS2_2 c hr,readS2_3 c hr,readS2_4 c hr,readS2_5 c hr,readS2_6 c hr,readS2_7 c hr,readS2_8 c hr,readS2_9 c hr,readS2_10 c hr,readS2_11 c hr,readS2_12 c hr,readS2_13 c hr,readS2_14 c hr,readS2_15 c hr,readS2_16 c hr]
  simp [Dv2_44,rate,
    S2_0,S2_1,S2_2,S2_3,S2_4,S2_5,S2_6,S2_7,S2_8,S2_9,S2_10,S2_11,S2_12,S2_13,S2_14,S2_15,S2_16,
    second,restore,zeroTail]
  have good : Regular a r := regular c hr
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

end
end Ericksen.AppendixJ.Exact
