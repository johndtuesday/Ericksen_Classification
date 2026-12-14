import AppendixJ.ExactPolar
import AppendixJ.ExactSpeed1
import AppendixJ.NormalForcing
import AppendixJ.ExactEnd0_0
import AppendixJ.ExactEndLinear0_0
import AppendixJ.ExactBrackets1
import AppendixJ.ExactRestore1
import AppendixJ.ExactEnd1_0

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

def Dt1_0 (a r : ℂ) (z : V) : ℂ :=
      (((((-29*a*z 0*z 3 +
      ((7*a^(2:ℕ)*r+12*a^(2:ℕ))/(r)*z 0*z 4 +
      -26*z 0*z 6)) +
      ((-8*a*z 0*z 7 +
      -27*z 0*z 10) +
      (-63*a*z 0*z 11 +
      -36*a*z 0*z 12))) +
      ((18*z 0*z 14 +
      (-19*z 0*z 15 +
      (-6*a^(2:ℕ)-6*r)/(a^(2:ℕ))*z 0*z 16)) +
      ((-29*a^(2:ℕ)*z 1*z 3 +
      (27*a^(3:ℕ)*r+20*a^(3:ℕ))/(r)*z 1*z 4) +
      (-34*a*z 1*z 6 +
      (-8*a^(2:ℕ)*r+16*a^(2:ℕ))/(r)*z 1*z 7)))) +
      (((-26*a*z 1*z 10 +
      ((-38*a^(2:ℕ)*r+12*a^(2:ℕ))/(r)*z 1*z 11 +
      -27*a^(2:ℕ)*z 1*z 12)) +
      ((33*a*z 1*z 14 +
      -19*a*z 1*z 15) +
      ((-6*a^(2:ℕ)-6*r)/(a)*z 1*z 16 +
      (-2*a^(3:ℕ)-2*a)*z 2*z 5))) +
      ((((5*a^(2:ℕ)+5)*z 2*z 8 +
      (-5*a^(4:ℕ)+7*a^(2:ℕ)*r-10*a^(2:ℕ)-5*r)/(2*a^(2:ℕ))*z 2*z 13) +
      (-38*a^(2:ℕ)*z 3*z 5 +
      47*a*z 3*z 8)) +
      ((-49*a*z 3*z 9 +
      (-39*a^(2:ℕ)-39*r)/(2*a)*z 3*z 13) +
      ((-4*a^(5:ℕ)+23*a^(3:ℕ)*r-2*a^(3:ℕ)-4*a*r)/(r)*z 4*z 5 +
      (-23*a^(2:ℕ)*r-6*a^(2:ℕ))/(r)*z 4*z 8))))) +
      (((((37*a^(2:ℕ)*r+8*a^(2:ℕ))/(r)*z 4*z 9 +
      ((-11*a^(2:ℕ)*r+6*a^(2:ℕ)-11*r^(2:ℕ)+6*r)/(2*r)*z 4*z 13 +
      -7*a*z 5*z 6)) +
      (((-4*a^(4:ℕ)-6*a^(2:ℕ)*r-12*a^(2:ℕ)-4*r)/(r)*z 5*z 7 +
      -13*a*z 5*z 10) +
      ((-4*a^(4:ℕ)-25*a^(2:ℕ)*r-8*a^(2:ℕ)-4*r)/(r)*z 5*z 11 +
      2*a^(2:ℕ)*z 5*z 12))) +
      (((-16*a*z 5*z 14 +
      -7*a*z 5*z 15) +
      ((-2*a^(2:ℕ)-2*r)/(a)*z 5*z 16 +
      (-12*a^(4:ℕ)-12*a^(2:ℕ)*r+3*a^(2:ℕ)-12*r)/(a^(2:ℕ))*z 6*z 8)) +
      ((-22*z 6*z 9 +
      (-7*a^(2:ℕ)-7*r)/(a^(2:ℕ))*z 6*z 13) +
      (21*a*z 7*z 8 +
      -16*a*z 7*z 9)))) +
      ((((-14*a^(2:ℕ)-14*r)/(a)*z 7*z 13 +
      (27*z 8*z 10 +
      23*a*z 8*z 11)) +
      ((-25*a*z 8*z 12 +
      10*z 8*z 14) +
      (5*z 8*z 15 +
      (-3*a^(2:ℕ)-3*r)/(a^(2:ℕ))*z 8*z 16))) +
      (((-28*z 9*z 10 +
      -13*a*z 9*z 11) +
      (3*z 9*z 14 +
      6*z 9*z 15)) +
      (((-2*a^(2:ℕ)-2*r)/(a^(2:ℕ))*z 10*z 13 +
      (-8*a^(2:ℕ)-8*r)/(a)*z 11*z 13) +
      ((-2*a^(2:ℕ)-2*r)/(a^(2:ℕ))*z 13*z 14 +
      (3*a^(2:ℕ)+3*r)/(2*a^(2:ℕ))*z 13*z 15))))))

theorem readDt1_0 (z : V) :
    quad a z (spatial (metric s u) 1 (lastField (metric s u) bx qx tx 0 0)) =
      Dt1_0 a r z := by
  have f := Normal.forcing c.spec a
  rw [radial_second _ _ (along f _) (grade_last _ _ _),shift_eq c.spec]
  simp only [readT0_0 c hr,T0_0,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readTL0_0 c hr]
  simp only [TL0_0,
    show (X (3 : Fin 17) : P) = bx 3 by rfl,
    show (X (4 : Fin 17) : P) = bx 4 by rfl,
    show (X (10 : Fin 17) : P) = qx 1 by rfl,
    show (X (11 : Fin 17) : P) = qx 2 by rfl,
    show (X (15 : Fin 17) : P) = tx 0 by rfl,dir_b,dir_q,dir_t]
  simp only [readY1_3 c hr,readY1_4 c hr,
    readE1_1 c hr,readE1_2 c hr,
    readT1_0 c hr,
    readS1_0 c hr,readS1_1 c hr,readS1_2 c hr,readS1_3 c hr,readS1_4 c hr,readS1_5 c hr,readS1_6 c hr,readS1_7 c hr,readS1_8 c hr,readS1_9 c hr,readS1_10 c hr,readS1_11 c hr,readS1_13 c hr,readS1_14 c hr,readS1_15 c hr]
  simp [Dt1_0,rate,
    Y1_3,Y1_4,
    E1_1,E1_2,
    T1_0,
    S1_0,S1_1,S1_2,S1_3,S1_4,S1_5,S1_6,S1_7,S1_8,S1_9,S1_10,S1_11,S1_13,S1_14,S1_15]
  have good : Regular a r := regular c hr
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

end
end Ericksen.AppendixJ.Exact
