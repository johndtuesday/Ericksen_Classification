import AppendixJ.UnmixTerminal0_1_1
import AppendixJ.UnmixTerminal1_0_1
import AppendixJ.UnmixEndLinear0_1
import AppendixJ.UnmixEndLinear1_1
import AppendixJ.UnmixEndLinear2_1
import AppendixJ.UnmixEnd1_1
import AppendixJ.NormalForcing

namespace Ericksen.AppendixJ.Unmixed
open MvPolynomial Jet Section Pivot Normal Quadratic Minus
noncomputable section
set_option maxHeartbeats 42000000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ
variable {s u h : ℂ}

variable (spec : Angle.Simple s u) (e : Pivot.scale s u = h)
include spec e

def M53 (h s : ℂ) (z : V) : ℂ :=
      ((((-4*z 0*z 16 +
      (-4*h-4*s+4)/(h*s)*z 2*z 8) +
      ((2*h+2*s-2)/(s)*z 2*z 13 +
      (4*h^(2:ℕ)+4*h*s-4*h-8*s)/(h*s*(h-1))*z 5*z 7)) +
      (((4*h^(2:ℕ)+4*h*s-4*h-8*s)/(h*s*(h-1))*z 5*z 11 +
      (-8*h-8*s+8)/(s)*z 6*z 8) +
      ((4*h^(2:ℕ)+4*h*s-4*h+12*s)/(s)*z 6*z 13 +
      (-8*h^(4:ℕ)-8*h^(3:ℕ)*s+24*h^(3:ℕ)+16*h^(2:ℕ)*s-24*h^(2:ℕ)-8*h*s+8*h-4*s^(2:ℕ))/(h*s*(h-1)^(2:ℕ))*z 8*z 10))) +
      ((((4*s)/(h*(h-1)^(2:ℕ))*z 8*z 14 +
      (4*s)/(h*(h-1)^(2:ℕ))*z 8*z 15) +
      (2*z 8*z 16 +
      -4*z 9*z 16)) +
      (((4*h^(2:ℕ)+4*h*s-4*h-4*s)/(s)*z 10*z 13 +
      2*z 13*z 14) +
      (-8*z 13*z 15 +
      -3*h*z 13*z 16))))

theorem readM53 (z : V) :
    quad 0 z (source s u 53) =
      M53 h s z := by
  change quad 0 z (defect (metric s u) 0 1 (tx 1)) = _
  simp only [defect,Fin.sum_univ_three,dir_t,map_add,map_sub,
    readDt0_1_1 spec e,readDt1_0_1 spec e,quad_mul,quad_b,var_b,base_b,labelCoeff,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    readTL0_1 spec (h := h),readTL1_1 spec (h := h),readTL2_1 spec e,readT1_1 spec e]
  simp [quad_b,var_b,base_b,cylinderPoint,cylinderPolynomials,Dt0_1_1,Dt1_0_1,TL0_1,TL1_1,TL2_1,M53,T1_1]
  have good : Check.Regular h s := regular spec e
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
