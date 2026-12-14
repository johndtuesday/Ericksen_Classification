import AppendixJ.ExactTerminal0_1
import AppendixJ.ExactTerminal1_0
import AppendixJ.ExactEndLinear0_0
import AppendixJ.ExactEndLinear1_0
import AppendixJ.ExactEndLinear2_0
import AppendixJ.ExactEnd0_0
import AppendixJ.ExactEnd1_0
import AppendixJ.NormalForcing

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

def M52 (a r : ℂ) (z : V) : ℂ :=
      (((((-28*a*z 0*z 3 +
      ((8*a^(2:ℕ))/(r)*z 0*z 4 +
      -36*z 0*z 6)) +
      ((-32*z 0*z 10 +
      -32*a*z 0*z 11) +
      (12*a*z 0*z 12 +
      -16*z 0*z 14))) +
      (((-20*z 0*z 15 +
      (-a^(2:ℕ)-r)/(a^(2:ℕ))*z 0*z 16) +
      (-28*a^(2:ℕ)*z 1*z 3 +
      (8*a^(3:ℕ))/(r)*z 1*z 4)) +
      ((-36*a*z 1*z 6 +
      -36*a*z 1*z 10) +
      (-44*a^(2:ℕ)*z 1*z 11 +
      -4*a^(2:ℕ)*z 1*z 12)))) +
      (((-12*a*z 1*z 14 +
      (-20*a*z 1*z 15 +
      (-a^(2:ℕ)-r)/(a)*z 1*z 16)) +
      (((-6*a^(3:ℕ)-6*a)*z 2*z 5 +
      (-2*a^(2:ℕ)-2)*z 2*z 8) +
      ((-3*a^(4:ℕ)-7*a^(2:ℕ)*r+3*a^(2:ℕ)-3*r)/(a^(2:ℕ))*z 2*z 13 +
      (4*a^(4:ℕ)+2*a^(2:ℕ)*r+44*a^(2:ℕ)+4*r)*z 3*z 5))) +
      ((((-4*a^(4:ℕ)-2*a^(2:ℕ)*r-36*a^(2:ℕ)-4*r)/(a)*z 3*z 8 +
      -28*a*z 3*z 9) +
      ((-2*a^(6:ℕ)-4*a^(4:ℕ)*r+17*a^(4:ℕ)-2*a^(2:ℕ)*r^(2:ℕ)+15*a^(2:ℕ)*r-2*r^(2:ℕ))/(a^(3:ℕ))*z 3*z 13 +
      (2*a^(5:ℕ)-2*a^(3:ℕ)*r+8*a^(3:ℕ)+2*a*r)/(r)*z 4*z 5)) +
      (((-2*a^(4:ℕ)+6*a^(2:ℕ)*r+4*a^(2:ℕ)-2*r)/(r)*z 4*z 8 +
      (8*a^(2:ℕ))/(r)*z 4*z 9) +
      ((a^(2:ℕ)*r+a^(2:ℕ)+r^(2:ℕ)+r)/(r)*z 4*z 13 +
      (4*a^(4:ℕ)+2*a^(2:ℕ)*r+4*r)/(a)*z 5*z 6))))) +
      (((((2*a^(4:ℕ)+22*a^(2:ℕ)*r+8*a^(2:ℕ)+2*r)/(r)*z 5*z 7 +
      ((4*a^(4:ℕ)+2*a^(2:ℕ)*r+18*a^(2:ℕ)+4*r)/(a)*z 5*z 10 +
      (2*a^(4:ℕ)-24*a^(2:ℕ)*r+8*a^(2:ℕ)+2*r)/(r)*z 5*z 11)) +
      ((-68*a^(2:ℕ)*z 5*z 12 +
      50*a*z 5*z 14) +
      (-14*a*z 5*z 15 +
      (-12*a^(2:ℕ)-12*r)/(a)*z 5*z 16))) +
      ((((8*a^(4:ℕ)+10*a^(2:ℕ)*r+24*a^(2:ℕ)+8*r)/(a^(2:ℕ))*z 6*z 8 +
      -36*z 6*z 9) +
      ((-2*a^(6:ℕ)-4*a^(4:ℕ)*r-14*a^(4:ℕ)-2*a^(2:ℕ)*r^(2:ℕ)-16*a^(2:ℕ)*r-2*r^(2:ℕ))/(a^(4:ℕ))*z 6*z 13 +
      (-2*a^(4:ℕ)-22*a^(2:ℕ)*r+4*a^(2:ℕ)-2*r)/(a*r)*z 7*z 8)) +
      (((a^(2:ℕ)+r)/(a)*z 7*z 13 +
      (-4*a^(4:ℕ)-2*a^(2:ℕ)*r-4*a^(2:ℕ)-4*r)/(a^(2:ℕ))*z 8*z 10) +
      ((-2*a^(4:ℕ)+18*a^(2:ℕ)*r+4*a^(2:ℕ)-2*r)/(a*r)*z 8*z 11 +
      72*a*z 8*z 12)))) +
      (((-44*z 8*z 14 +
      (12*z 8*z 15 +
      (9*a^(2:ℕ)+9*r)/(a^(2:ℕ))*z 8*z 16)) +
      ((-28*z 9*z 10 +
      -56*a*z 9*z 11) +
      (-32*a*z 9*z 12 +
      16*z 9*z 14))) +
      (((-24*z 9*z 15 +
      (-7*a^(2:ℕ)-7*r)/(a^(2:ℕ))*z 9*z 16) +
      ((-2*a^(6:ℕ)-4*a^(4:ℕ)*r-5*a^(4:ℕ)-2*a^(2:ℕ)*r^(2:ℕ)-7*a^(2:ℕ)*r-2*r^(2:ℕ))/(a^(4:ℕ))*z 10*z 13 +
      (-15*a^(2:ℕ)-15*r)/(a)*z 11*z 13)) +
      (((-15*a^(2:ℕ)-15*r)/(a)*z 12*z 13 +
      (6*a^(2:ℕ)+6*r)/(a^(2:ℕ))*z 13*z 14) +
      ((-4*a^(2:ℕ)-4*r)/(a^(2:ℕ))*z 13*z 15 +
      (-2*a^(4:ℕ)-4*a^(2:ℕ)*r-2*r^(2:ℕ))/(a^(4:ℕ))*z 13*z 16))))))

theorem readM52 (z : V) :
    quad a z (source s u 52) =
      M52 a r z := by
  change quad a z (defect (metric s u) 0 1 (tx 0)) = _
  simp only [defect,Fin.sum_univ_three,dir_t,map_add,map_sub,
    readDt0_1 c hr,readDt1_0 c hr,quad_mul,quad_b,var_b,base_b,labelCoeff,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    readTL0_0 c hr,readTL1_0 c hr,readTL2_0 c hr,readT0_0 c hr,readT1_0 c hr]
  simp [quad_b,var_b,base_b,cylinderPoint,cylinderPolynomials,Dt0_1,Dt1_0,TL0_0,TL1_0,TL2_0,M52,T0_0,T1_0]
  have good : Regular a r := regular c hr
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

end
end Ericksen.AppendixJ.Exact
