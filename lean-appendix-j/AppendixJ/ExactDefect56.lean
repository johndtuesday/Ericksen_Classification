import AppendixJ.ExactTerminal1_2
import AppendixJ.ExactTerminal2_1
import AppendixJ.ExactEndLinear0_0
import AppendixJ.ExactEndLinear1_0
import AppendixJ.ExactEndLinear2_0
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

def M56 (a r : ℂ) (z : V) : ℂ :=
      (((((((-20*a^(3:ℕ)-20*a)*z 0*z 5 +
      (-20*a^(2:ℕ)-20)*z 0*z 8) +
      ((-a^(4:ℕ)-a^(2:ℕ)*r-7*a^(2:ℕ)-r)/(a^(2:ℕ))*z 0*z 13 +
      (-12*a^(4:ℕ)-12*a^(2:ℕ))*z 1*z 5)) +
      (((-12*a^(3:ℕ)-12*a)*z 1*z 8 +
      (a^(4:ℕ)+a^(2:ℕ)*r-5*a^(2:ℕ)+r)/(a)*z 1*z 13) +
      ((-a^(2:ℕ)-1)*z 2*z 10 +
      (-a^(3:ℕ)-a)*z 2*z 11))) +
      ((((4*a^(3:ℕ))/(a^(2:ℕ)+r)*z 2*z 12 +
      (-5*a^(4:ℕ)-17*a^(2:ℕ)*r-7*a^(2:ℕ)-5*r)/(a^(2:ℕ)+r)*z 2*z 14) +
      ((-a^(2:ℕ)-1)*z 2*z 15 +
      (2*a^(4:ℕ)+a^(2:ℕ)*r+2*a^(2:ℕ)+2*r)/(2*a^(2:ℕ))*z 2*z 16)) +
      ((-34*a^(2:ℕ)*z 3*z 3 +
      (-2*a^(5:ℕ)+22*a^(3:ℕ)*r-2*a*r)/(r)*z 3*z 4) +
      ((-4*a^(4:ℕ)-48*a^(2:ℕ)*r-24*a^(2:ℕ)-4*r)/(a)*z 3*z 6 +
      ((-2*a^(4:ℕ)+28*a^(2:ℕ)*r-2*r)/(r)*z 3*z 7 +
      -32*a*z 3*z 10))))) +
      (((((-2*a^(4:ℕ)-6*a^(2:ℕ)*r-2*r)/(r)*z 3*z 11 +
      -46*a^(2:ℕ)*z 3*z 12) +
      (8*a*z 3*z 14 +
      -8*a*z 3*z 15)) +
      (((-8*a^(2:ℕ)-8*r)/(a)*z 3*z 16 +
      (-50*a^(4:ℕ))/(r)*z 4*z 4) +
      (122*a^(2:ℕ)*z 4*z 6 +
      (-38*a^(3:ℕ)*r-76*a^(3:ℕ))/(r)*z 4*z 7))) +
      ((((a^(4:ℕ)-a^(2:ℕ)*r+r)/(r)*z 4*z 10 +
      (-a^(5:ℕ)-a^(3:ℕ)*r-72*a^(3:ℕ)-a*r)/(r)*z 4*z 11) +
      ((2*a^(5:ℕ)+10*a^(3:ℕ)*r+2*a^(3:ℕ)+2*a*r)/(r)*z 4*z 12 +
      (-a^(4:ℕ)+3*a^(2:ℕ)*r-r)/(r)*z 4*z 14)) +
      (((-a^(4:ℕ)-a^(2:ℕ)*r-r)/(r)*z 4*z 15 +
      (-3*a^(2:ℕ)*r-2*a^(2:ℕ)-3*r^(2:ℕ)-2*r)/(2*r)*z 4*z 16) +
      ((-10*a^(4:ℕ)-10*a^(2:ℕ))*z 5*z 5 +
      ((4*a^(3:ℕ)+4*a)*z 5*z 8 +
      (-16*a^(3:ℕ)-16*a)*z 5*z 9)))))) +
      ((((((-6*a^(4:ℕ)-5*a^(2:ℕ)*r-4*a^(2:ℕ)-6*r)/(a)*z 5*z 13 +
      (8-68*r)*z 6*z 6) +
      (128*a*z 6*z 7 +
      (27-44*r)*z 6*z 10)) +
      ((97*a*z 6*z 11 +
      -14*a*z 6*z 12) +
      (-19*z 6*z 14 +
      -z 6*z 15))) +
      ((((2*a^(2:ℕ)+2*r)/(a^(2:ℕ))*z 6*z 16 +
      (-4*a^(4:ℕ)-18*a^(2:ℕ)*r-24*a^(2:ℕ)-4*r)/(r)*z 7*z 7) +
      (42*a*z 7*z 10 +
      (-6*a^(4:ℕ)+10*a^(2:ℕ)*r-44*a^(2:ℕ)-6*r)/(r)*z 7*z 11)) +
      (((2*a^(4:ℕ)+24*a^(2:ℕ)*r+4*a^(2:ℕ)+2*r)/(r)*z 7*z 12 +
      -16*a*z 7*z 14) +
      (22*a*z 7*z 15 +
      ((7*a^(2:ℕ)+7*r)/(a)*z 7*z 16 +
      (10*a^(2:ℕ)+10)*z 8*z 8))))) +
      (((((-16*a^(2:ℕ)-16)*z 8*z 9 +
      (-6*a^(4:ℕ)-11*a^(2:ℕ)*r-a^(2:ℕ)-6*r)/(a^(2:ℕ))*z 8*z 13) +
      ((3*a^(4:ℕ)+3*a^(2:ℕ)*r-3*a^(2:ℕ)+3*r)/(a^(2:ℕ))*z 9*z 13 +
      12*z 10*z 10)) +
      ((36*a*z 10*z 11 +
      -22*a*z 10*z 12) +
      (-16*z 10*z 14 +
      (18*z 10*z 15 +
      (a^(2:ℕ)+r)/(a^(2:ℕ))*z 10*z 16)))) +
      ((((-2*a^(4:ℕ)-2*a^(2:ℕ)*r-20*a^(2:ℕ)-2*r)/(r)*z 11*z 11 +
      (2*a^(4:ℕ)+8*a^(2:ℕ)*r+4*a^(2:ℕ)+2*r)/(r)*z 11*z 12) +
      (-16*a*z 11*z 14 +
      -4*a^(2:ℕ)*z 12*z 12)) +
      ((4*a*z 12*z 14 +
      (-2*a^(6:ℕ)-6*a^(4:ℕ)*r+a^(4:ℕ)-4*a^(2:ℕ)*r^(2:ℕ)-a^(2:ℕ)*r-2*r^(2:ℕ))/(2*a^(4:ℕ))*z 13*z 13) +
      (-6*z 14*z 14 +
      (-10*z 14*z 15 +
      (3*a^(2:ℕ)+3*r)/(a^(2:ℕ))*z 14*z 16)))))))

theorem readM56 (z : V) :
    quad a z (source s u 56) =
      M56 a r z := by
  change quad a z (defect (metric s u) 1 2 (tx 0)) = _
  simp only [defect,Fin.sum_univ_three,dir_t,map_add,map_sub,
    readDt1_2 c hr,readDt2_1 c hr,quad_mul,quad_b,var_b,base_b,labelCoeff,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    readTL0_0 c hr,readTL1_0 c hr,readTL2_0 c hr]
  simp [quad_b,var_b,base_b,cylinderPoint,cylinderPolynomials,Dt1_2,Dt2_1,TL0_0,TL1_0,TL2_0,M56]
  have good : Regular a r := regular c hr
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  jet_ring good z

end
end Ericksen.AppendixJ.Exact
