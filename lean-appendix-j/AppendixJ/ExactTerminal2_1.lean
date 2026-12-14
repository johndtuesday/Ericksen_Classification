import AppendixJ.ExactPolar
import AppendixJ.ExactSpeed2
import AppendixJ.NormalForcing
import AppendixJ.ExactEnd1_0
import AppendixJ.ExactEndLinear1_0
import AppendixJ.ExactBrackets2
import AppendixJ.ExactRestore2
import AppendixJ.ExactEnd2_0
import AppendixJ.ExactEnd2_1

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

def Dt2_1 (a r : ℂ) (z : V) : ℂ :=
      (((((((17*a^(3:ℕ)+17*a)*z 0*z 5 +
      (20*a^(2:ℕ)+20)*z 0*z 8) +
      ((8-36*r)*z 0*z 13 +
      (13*a^(4:ℕ)+13*a^(2:ℕ))*z 1*z 5)) +
      (((24*a^(3:ℕ)+24*a)*z 1*z 8 +
      (-11*a^(4:ℕ)-11*a^(2:ℕ)*r+13*a^(2:ℕ)-11*r)/(2*a)*z 1*z 13) +
      ((-5*a^(4:ℕ)*r+a^(4:ℕ)-5*a^(2:ℕ)*r+a^(2:ℕ))/(4*(a^(2:ℕ)+r))*z 2*z 2 +
      ((5*a^(3:ℕ)+5*a)*z 2*z 3 +
      (-5*a^(4:ℕ)-5*a^(2:ℕ))/(2)*z 2*z 4)))) +
      ((((-a^(2:ℕ)-1)/(2)*z 2*z 6 +
      (5*a^(3:ℕ)+5*a)*z 2*z 7) +
      ((a^(2:ℕ)+1)*z 2*z 10 +
      (4*a^(3:ℕ)+4*a)*z 2*z 11)) +
      (((-2*a^(3:ℕ))/(a^(2:ℕ)+r)*z 2*z 12 +
      (2*a^(4:ℕ)+2*a^(2:ℕ)*r+10*a^(2:ℕ)+2*r)/(a^(2:ℕ)+r)*z 2*z 14) +
      ((-2*a^(4:ℕ)-a^(2:ℕ)*r-4*a^(2:ℕ)-2*r)/(2*a^(2:ℕ))*z 2*z 16 +
      (34*a^(2:ℕ)*z 3*z 3 +
      (-52*a^(3:ℕ)*r-4*a^(3:ℕ))/(r)*z 3*z 4))))) +
      (((((-4*a^(4:ℕ)-68*a^(2:ℕ)*r+14*a^(2:ℕ)-4*r)/(a)*z 3*z 6 +
      (-24*a^(2:ℕ)*r-4*a^(2:ℕ))/(r)*z 3*z 7) +
      (18*a*z 3*z 10 +
      (54*a^(2:ℕ)*r-4*a^(2:ℕ))/(r)*z 3*z 11)) +
      ((64*a^(2:ℕ)*z 3*z 12 +
      -12*a*z 3*z 14) +
      (20*a*z 3*z 15 +
      ((12*a^(2:ℕ)+12*r)/(a)*z 3*z 16 +
      (-5*a^(6:ℕ)-5*a^(4:ℕ)*r-97*a^(4:ℕ)-5*a^(2:ℕ)*r)/(4*r)*z 4*z 4)))) +
      (((8*a^(2:ℕ)*z 4*z 6 +
      (4*a^(5:ℕ)-24*a^(3:ℕ)*r-12*a^(3:ℕ)+4*a*r)/(r)*z 4*z 7) +
      ((-80*a^(2:ℕ)*r-2*a^(2:ℕ))/(r)*z 4*z 10 +
      (4*a^(5:ℕ)+4*a^(3:ℕ)*r+4*a*r)/(r)*z 4*z 11)) +
      (((-2*a^(5:ℕ)+5*a^(3:ℕ)*r-2*a^(3:ℕ)-2*a*r)/(r)*z 4*z 12 +
      (34*a^(2:ℕ)*r+2*a^(2:ℕ))/(r)*z 4*z 14) +
      ((2*a^(2:ℕ))/(r)*z 4*z 15 +
      ((a^(2:ℕ)*r+2*a^(2:ℕ)+r^(2:ℕ)+2*r)/(2*r)*z 4*z 16 +
      (-2*a^(4:ℕ)-2*a^(2:ℕ))*z 5*z 5)))))) +
      ((((((a^(3:ℕ)+a)*z 5*z 8 +
      (-5*a^(3:ℕ)-5*a)*z 5*z 9) +
      ((7*a^(4:ℕ)+12*a^(2:ℕ)*r+2*a^(2:ℕ)+7*r)/(a)*z 5*z 13 +
      (a^(4:ℕ)-363*a^(2:ℕ)*r-23*a^(2:ℕ)+r)/(4*a^(2:ℕ))*z 6*z 6)) +
      ((34*a*z 6*z 7 +
      (-a^(4:ℕ)-41*a^(2:ℕ)*r-12*a^(2:ℕ)-r)/(a^(2:ℕ))*z 6*z 10) +
      (15*a*z 6*z 11 +
      (13*a*z 6*z 12 +
      2*z 6*z 14)))) +
      (((-9*z 6*z 15 +
      (-2*a^(2:ℕ)-2*r)/(a^(2:ℕ))*z 6*z 16) +
      ((-2*a^(2:ℕ))/(r)*z 7*z 7 +
      -a*z 7*z 10)) +
      (((17*a^(2:ℕ)*r+2*a^(2:ℕ))/(r)*z 7*z 11 +
      (-2*a^(4:ℕ)+15*a^(2:ℕ)*r-4*a^(2:ℕ)-2*r)/(r)*z 7*z 12) +
      (-5*a*z 7*z 14 +
      (15*a*z 7*z 15 +
      (a^(2:ℕ)+r)/(a)*z 7*z 16))))) +
      (((((-11*a^(2:ℕ)-11)*z 8*z 8 +
      (10*a^(2:ℕ)+10)*z 8*z 9) +
      ((15*a^(4:ℕ)+45*a^(2:ℕ)*r+3*a^(2:ℕ)+15*r)/(2*a^(2:ℕ))*z 8*z 13 +
      (-a^(4:ℕ)-a^(2:ℕ)*r+7*a^(2:ℕ)-r)/(2*a^(2:ℕ))*z 9*z 13)) +
      ((-8*z 10*z 10 +
      -4*a*z 10*z 11) +
      (27*a*z 10*z 12 +
      (12*z 10*z 14 +
      -18*z 10*z 15)))) +
      ((((-2*a^(2:ℕ)-2*r)/(a^(2:ℕ))*z 10*z 16 +
      (4*a^(2:ℕ))/(r)*z 11*z 11) +
      ((-2*a^(4:ℕ)-5*a^(2:ℕ)*r-4*a^(2:ℕ)-2*r)/(r)*z 11*z 12 +
      (16*a*z 11*z 14 +
      3*a^(2:ℕ)*z 12*z 12))) +
      ((-5*a*z 12*z 14 +
      (a^(6:ℕ)+3*a^(4:ℕ)*r-a^(4:ℕ)+2*a^(2:ℕ)*r^(2:ℕ)+r^(2:ℕ))/(2*a^(4:ℕ))*z 13*z 13) +
      (4*z 14*z 14 +
      (3*z 14*z 15 +
      (-2*a^(2:ℕ)-2*r)/(a^(2:ℕ))*z 14*z 16)))))))

theorem readDt2_1 (z : V) :
    quad a z (spatial (metric s u) 2 (lastField (metric s u) bx qx tx 1 0)) =
      Dt2_1 a r z := by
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
  simp only [readY2_3 c hr,readY2_4 c hr,readY2_7 c hr,
    readE2_1 c hr,readE2_2 c hr,readE2_3 c hr,readE2_5 c hr,
    readT2_0 c hr,readT2_1 c hr,
    readS2_0 c hr,readS2_1 c hr,readS2_2 c hr,readS2_3 c hr,readS2_4 c hr,readS2_5 c hr,readS2_6 c hr,readS2_7 c hr,readS2_8 c hr,readS2_9 c hr,readS2_10 c hr,readS2_11 c hr,readS2_12 c hr,readS2_13 c hr,readS2_14 c hr,readS2_15 c hr,readS2_16 c hr]
  simp [Dt2_1,rate,
    Y2_3,Y2_4,Y2_7,
    E2_1,E2_2,E2_3,E2_5,
    T2_0,T2_1,
    S2_0,S2_1,S2_2,S2_3,S2_4,S2_5,S2_6,S2_7,S2_8,S2_9,S2_10,S2_11,S2_12,S2_13,S2_14,S2_15,S2_16]
  have good : Regular a r := regular c hr
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

end
end Ericksen.AppendixJ.Exact
