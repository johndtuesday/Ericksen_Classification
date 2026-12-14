import AppendixJ.ExactPolar
import AppendixJ.ExactSpeed0
import AppendixJ.NormalForcing
import AppendixJ.ExactEnd1_0
import AppendixJ.ExactEndLinear1_0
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

def Dt0_1 (a r : ℂ) (z : V) : ℂ :=
      (((((-64*a*z 0*z 3 +
      ((8*a^(2:ℕ)*r+24*a^(2:ℕ))/(r)*z 0*z 4 +
      -71*z 0*z 6)) +
      ((-9*a*z 0*z 7 +
      -66*z 0*z 10) +
      (-112*a*z 0*z 11 +
      -36*a*z 0*z 12))) +
      (((8*z 0*z 14 +
      -43*z 0*z 15) +
      ((-9*a^(2:ℕ)-9*r)/(a^(2:ℕ))*z 0*z 16 +
      -64*a^(2:ℕ)*z 1*z 3)) +
      (((24*a^(3:ℕ)*r+36*a^(3:ℕ))/(r)*z 1*z 4 +
      -79*a*z 1*z 6) +
      ((-9*a^(2:ℕ)*r+24*a^(2:ℕ))/(r)*z 1*z 7 +
      -65*a*z 1*z 10)))) +
      (((((-89*a^(2:ℕ)*r+18*a^(2:ℕ))/(r)*z 1*z 11 +
      -40*a^(2:ℕ)*z 1*z 12) +
      (32*a*z 1*z 14 +
      -43*a*z 1*z 15)) +
      (((-9*a^(2:ℕ)-9*r)/(a)*z 1*z 16 +
      (-10*a^(3:ℕ)-10*a)*z 2*z 5) +
      ((4*a^(2:ℕ)+4)*z 2*z 8 +
      (-12*a^(4:ℕ)-4*a^(2:ℕ)*r-9*a^(2:ℕ)-12*r)/(2*a^(2:ℕ))*z 2*z 13))) +
      ((((4*a^(4:ℕ)+2*a^(2:ℕ)*r-5*a^(2:ℕ)+4*r)*z 3*z 5 +
      (-4*a^(4:ℕ)-2*a^(2:ℕ)*r+26*a^(2:ℕ)-4*r)/(a)*z 3*z 8) +
      (-84*a*z 3*z 9 +
      (-2*a^(6:ℕ)-4*a^(4:ℕ)*r-9*a^(4:ℕ)-2*a^(2:ℕ)*r^(2:ℕ)-11*a^(2:ℕ)*r-2*r^(2:ℕ))/(a^(3:ℕ))*z 3*z 13)) +
      (((-4*a^(5:ℕ)+17*a^(3:ℕ)*r+4*a^(3:ℕ)-4*a*r)/(r)*z 4*z 5 +
      (-2*a^(4:ℕ)-15*a^(2:ℕ)*r-4*a^(2:ℕ)-2*r)/(r)*z 4*z 8) +
      ((32*a^(2:ℕ)*r+18*a^(2:ℕ))/(r)*z 4*z 9 +
      (-5*a^(2:ℕ)*r+10*a^(2:ℕ)-5*r^(2:ℕ)+10*r)/(2*r)*z 4*z 13))))) +
      ((((((4*a^(4:ℕ)+2*a^(2:ℕ)*r-12*a^(2:ℕ)+4*r)/(a)*z 5*z 6 +
      (-4*a^(4:ℕ)+8*a^(2:ℕ)*r-10*a^(2:ℕ)-4*r)/(r)*z 5*z 7) +
      ((4*a^(4:ℕ)+2*a^(2:ℕ)*r-4*a^(2:ℕ)+4*r)/(a)*z 5*z 10 +
      (-4*a^(4:ℕ)-52*a^(2:ℕ)*r-4*a^(2:ℕ)-4*r)/(r)*z 5*z 11)) +
      ((-63*a^(2:ℕ)*z 5*z 12 +
      28*a*z 5*z 14) +
      (-20*a*z 5*z 15 +
      (-14*a^(2:ℕ)-14*r)/(a)*z 5*z 16))) +
      ((((-8*a^(4:ℕ)-6*a^(2:ℕ)*r+24*a^(2:ℕ)-8*r)/(a^(2:ℕ))*z 6*z 8 +
      -67*z 6*z 9) +
      ((-2*a^(6:ℕ)-4*a^(4:ℕ)*r-23*a^(4:ℕ)-2*a^(2:ℕ)*r^(2:ℕ)-25*a^(2:ℕ)*r-2*r^(2:ℕ))/(a^(4:ℕ))*z 6*z 13 +
      (-2*a^(4:ℕ)+3*a^(2:ℕ)*r+4*a^(2:ℕ)-2*r)/(a*r)*z 7*z 8)) +
      ((-21*a*z 7*z 9 +
      (-27*a^(2:ℕ)-27*r)/(2*a)*z 7*z 13) +
      ((-4*a^(4:ℕ)-2*a^(2:ℕ)*r+28*a^(2:ℕ)-4*r)/(a^(2:ℕ))*z 8*z 10 +
      (-2*a^(4:ℕ)+46*a^(2:ℕ)*r+4*a^(2:ℕ)-2*r)/(a*r)*z 8*z 11)))) +
      ((((39*a*z 8*z 12 +
      -29*z 8*z 14) +
      (19*z 8*z 15 +
      (5*a^(2:ℕ)+5*r)/(a^(2:ℕ))*z 8*z 16)) +
      ((-67*z 9*z 10 +
      -66*a*z 9*z 11) +
      (-32*a*z 9*z 12 +
      20*z 9*z 14))) +
      (((-18*z 9*z 15 +
      (-7*a^(2:ℕ)-7*r)/(a^(2:ℕ))*z 9*z 16) +
      ((-2*a^(6:ℕ)-4*a^(4:ℕ)*r-7*a^(4:ℕ)-2*a^(2:ℕ)*r^(2:ℕ)-9*a^(2:ℕ)*r-2*r^(2:ℕ))/(a^(4:ℕ))*z 10*z 13 +
      (-22*a^(2:ℕ)-22*r)/(a)*z 11*z 13)) +
      (((-15*a^(2:ℕ)-15*r)/(a)*z 12*z 13 +
      (3*a^(2:ℕ)+3*r)/(a^(2:ℕ))*z 13*z 14) +
      ((-5*a^(2:ℕ)-5*r)/(2*a^(2:ℕ))*z 13*z 15 +
      (-2*a^(4:ℕ)-4*a^(2:ℕ)*r-2*r^(2:ℕ))/(a^(4:ℕ))*z 13*z 16))))))

theorem readDt0_1 (z : V) :
    quad a z (spatial (metric s u) 0 (lastField (metric s u) bx qx tx 1 0)) =
      Dt0_1 a r z := by
  have f := Normal.forcing c.spec a
  rw [radial_second _ _ (along f _) (grade_last _ _ _),shift_eq c.spec]
  simp only [readT1_0 c hr,T1_0,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readTL1_0 c hr]
  simp only [TL1_0,
    show (X (3 : Fin 17) : P) = bx 3 by rfl,
    show (X (4 : Fin 17) : P) = bx 4 by rfl,
    show (X (7 : Fin 17) : P) = bx 7 by rfl,
    show (X (10 : Fin 17) : P) = qx 1 by rfl,
    show (X (11 : Fin 17) : P) = qx 2 by rfl,
    show (X (12 : Fin 17) : P) = qx 3 by rfl,
    show (X (14 : Fin 17) : P) = qx 5 by rfl,
    show (X (15 : Fin 17) : P) = tx 0 by rfl,
    show (X (16 : Fin 17) : P) = tx 1 by rfl,dir_b,dir_q,dir_t]
  simp only [readY0_3 c hr,readY0_4 c hr,readY0_7 c hr,
    readE0_1 c hr,readE0_2 c hr,readE0_3 c hr,readE0_5 c hr,
    readT0_0 c hr,readT0_1 c hr,
    readS0_0 c hr,readS0_1 c hr,readS0_2 c hr,readS0_3 c hr,readS0_4 c hr,readS0_5 c hr,readS0_6 c hr,readS0_7 c hr,readS0_8 c hr,readS0_9 c hr,readS0_10 c hr,readS0_11 c hr,readS0_12 c hr,readS0_13 c hr,readS0_14 c hr,readS0_15 c hr,readS0_16 c hr]
  simp [Dt0_1,rate,
    Y0_3,Y0_4,Y0_7,
    E0_1,E0_2,E0_3,E0_5,
    T0_0,T0_1,
    S0_0,S0_1,S0_2,S0_3,S0_4,S0_5,S0_6,S0_7,S0_8,S0_9,S0_10,S0_11,S0_12,S0_13,S0_14,S0_15,S0_16]
  have good : Regular a r := regular c hr
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

end
end Ericksen.AppendixJ.Exact
