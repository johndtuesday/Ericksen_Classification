import AppendixJ.ExactPolar
import AppendixJ.ExactSpeed1
import AppendixJ.NormalForcing
import AppendixJ.ExactEnd2_0
import AppendixJ.ExactEndLinear2_0
import AppendixJ.ExactBrackets1
import AppendixJ.ExactRestore1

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

def Dt1_2 (a r : ℂ) (z : V) : ℂ :=
      (((((((-3*a^(3:ℕ)-3*a)*z 0*z 5 +
      (-a^(4:ℕ)-37*a^(2:ℕ)*r+a^(2:ℕ)-r)/(a^(2:ℕ))*z 0*z 13) +
      ((a^(4:ℕ)+a^(2:ℕ))*z 1*z 5 +
      (12*a^(3:ℕ)+12*a)*z 1*z 8)) +
      (((-9*a^(4:ℕ)-9*a^(2:ℕ)*r+3*a^(2:ℕ)-9*r)/(2*a)*z 1*z 13 +
      (-5*a^(4:ℕ)*r+a^(4:ℕ)-5*a^(2:ℕ)*r+a^(2:ℕ))/(4*(a^(2:ℕ)+r))*z 2*z 2) +
      ((5*a^(3:ℕ)+5*a)*z 2*z 3 +
      (-5*a^(4:ℕ)-5*a^(2:ℕ))/(2)*z 2*z 4))) +
      ((((-a^(2:ℕ)-1)/(2)*z 2*z 6 +
      (5*a^(3:ℕ)+5*a)*z 2*z 7) +
      ((3*a^(3:ℕ)+3*a)*z 2*z 11 +
      (2*a^(3:ℕ))/(a^(2:ℕ)+r)*z 2*z 12)) +
      (((-3*a^(4:ℕ)-15*a^(2:ℕ)*r+3*a^(2:ℕ)-3*r)/(a^(2:ℕ)+r)*z 2*z 14 +
      (-a^(2:ℕ)-1)*z 2*z 15) +
      (-z 2*z 16 +
      ((-2*a^(5:ℕ)-30*a^(3:ℕ)*r-4*a^(3:ℕ)-2*a*r)/(r)*z 3*z 4 +
      (-8*a^(4:ℕ)-116*a^(2:ℕ)*r-12*a^(2:ℕ)-8*r)/(a)*z 3*z 6))))) +
      (((((-2*a^(4:ℕ)+6*a^(2:ℕ)*r-4*a^(2:ℕ)-2*r)/(r)*z 3*z 7 +
      -14*a*z 3*z 10) +
      ((-2*a^(4:ℕ)+48*a^(2:ℕ)*r-4*a^(2:ℕ)-2*r)/(r)*z 3*z 11 +
      18*a^(2:ℕ)*z 3*z 12)) +
      ((-4*a*z 3*z 14 +
      12*a*z 3*z 15) +
      ((4*a^(2:ℕ)+4*r)/(a)*z 3*z 16 +
      (-5*a^(6:ℕ)-5*a^(4:ℕ)*r-297*a^(4:ℕ)-5*a^(2:ℕ)*r)/(4*r)*z 4*z 4))) +
      (((132*a^(2:ℕ)*z 4*z 6 +
      (4*a^(5:ℕ)-62*a^(3:ℕ)*r-86*a^(3:ℕ)+4*a*r)/(r)*z 4*z 7) +
      ((a^(4:ℕ)-81*a^(2:ℕ)*r-2*a^(2:ℕ)+r)/(r)*z 4*z 10 +
      (3*a^(5:ℕ)+3*a^(3:ℕ)*r-72*a^(3:ℕ)+3*a*r)/(r)*z 4*z 11)) +
      ((15*a^(3:ℕ)*z 4*z 12 +
      (-a^(4:ℕ)+37*a^(2:ℕ)*r+2*a^(2:ℕ)-r)/(r)*z 4*z 14) +
      ((-a^(4:ℕ)-a^(2:ℕ)*r+2*a^(2:ℕ)-r)/(r)*z 4*z 15 +
      ((-a^(2:ℕ)-r)*z 4*z 16 +
      (-12*a^(4:ℕ)-12*a^(2:ℕ))*z 5*z 5)))))) +
      ((((((2*a^(3:ℕ)+2*a)*z 5*z 8 +
      (-21*a^(3:ℕ)-21*a)*z 5*z 9) +
      ((a^(4:ℕ)+7*a^(2:ℕ)*r-2*a^(2:ℕ)+r)/(a)*z 5*z 13 +
      (a^(4:ℕ)-635*a^(2:ℕ)*r+9*a^(2:ℕ)+r)/(4*a^(2:ℕ))*z 6*z 6)) +
      ((162*a*z 6*z 7 +
      (-a^(4:ℕ)-85*a^(2:ℕ)*r+16*a^(2:ℕ)-r)/(a^(2:ℕ))*z 6*z 10) +
      (111*a*z 6*z 11 +
      -a*z 6*z 12))) +
      (((-17*z 6*z 14 +
      -7*z 6*z 15) +
      ((-4*a^(4:ℕ)-16*a^(2:ℕ)*r-24*a^(2:ℕ)-4*r)/(r)*z 7*z 7 +
      44*a*z 7*z 10)) +
      (((-6*a^(4:ℕ)+18*a^(2:ℕ)*r-40*a^(2:ℕ)-6*r)/(r)*z 7*z 11 +
      32*a^(2:ℕ)*z 7*z 12) +
      (-16*a*z 7*z 14 +
      (30*a*z 7*z 15 +
      (6*a^(2:ℕ)+6*r)/(a)*z 7*z 16))))) +
      (((((-2*a^(2:ℕ)-2)*z 8*z 8 +
      (-6*a^(2:ℕ)-6)*z 8*z 9) +
      ((2*a^(4:ℕ)+15*a^(2:ℕ)*r+2*r)/(a^(2:ℕ))*z 8*z 13 +
      (5*a^(4:ℕ)+5*a^(2:ℕ)*r+a^(2:ℕ)+5*r)/(2*a^(2:ℕ))*z 9*z 13)) +
      ((4*z 10*z 10 +
      32*a*z 10*z 11) +
      (5*a*z 10*z 12 +
      -4*z 10*z 14))) +
      ((((-a^(2:ℕ)-r)/(a^(2:ℕ))*z 10*z 16 +
      (-2*a^(4:ℕ)-2*a^(2:ℕ)*r-16*a^(2:ℕ)-2*r)/(r)*z 11*z 11) +
      (3*a^(2:ℕ)*z 11*z 12 +
      -a^(2:ℕ)*z 12*z 12)) +
      ((-a*z 12*z 14 +
      (-a^(6:ℕ)-3*a^(4:ℕ)*r-2*a^(2:ℕ)*r^(2:ℕ)-a^(2:ℕ)*r-r^(2:ℕ))/(2*a^(4:ℕ))*z 13*z 13) +
      (-2*z 14*z 14 +
      (-7*z 14*z 15 +
      (a^(2:ℕ)+r)/(a^(2:ℕ))*z 14*z 16)))))))

theorem readDt1_2 (z : V) :
    quad a z (spatial (metric s u) 1 (lastField (metric s u) bx qx tx 2 0)) =
      Dt1_2 a r z := by
  have f := Normal.forcing c.spec a
  rw [radial_second _ _ (along f _) (grade_last _ _ _),shift_eq c.spec]
  simp only [readT2_0 c hr,T2_0,splitPolar,pairPolar,unitPolar,negativePolar]
  rw [readTL2_0 c hr]
  simp only [TL2_0,
    show (X (5 : Fin 17) : P) = bx 5 by rfl,
    show (X (8 : Fin 17) : P) = bx 8 by rfl,
    show (X (13 : Fin 17) : P) = qx 4 by rfl,dir_b,dir_q,dir_t]
  simp only [readY1_5 c hr,readY1_8 c hr,
    readE1_4 c hr,
    readS1_0 c hr,readS1_1 c hr,readS1_2 c hr,readS1_3 c hr,readS1_4 c hr,readS1_5 c hr,readS1_6 c hr,readS1_7 c hr,readS1_8 c hr,readS1_9 c hr,readS1_10 c hr,readS1_11 c hr,readS1_12 c hr,readS1_13 c hr,readS1_14 c hr,readS1_15 c hr,readS1_16 c hr]
  simp [Dt1_2,rate,
    Y1_5,Y1_8,
    E1_4,
    S1_0,S1_1,S1_2,S1_3,S1_4,S1_5,S1_6,S1_7,S1_8,S1_9,S1_10,S1_11,S1_12,S1_13,S1_14,S1_15,S1_16]
  have good : Regular a r := regular c hr
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

end
end Ericksen.AppendixJ.Exact
