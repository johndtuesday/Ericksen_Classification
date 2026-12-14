import AppendixJ.UnmixTerminal0_1_0
import AppendixJ.UnmixTerminal1_0_0
import AppendixJ.UnmixEndLinear0_0
import AppendixJ.UnmixEndLinear1_0
import AppendixJ.UnmixEndLinear2_0
import AppendixJ.UnmixEnd1_0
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

def M52 (h s : ℂ) (z : V) : ℂ :=
      (((((8)/(h-1)*z 0*z 4 +
      (-36*z 0*z 6 +
      -32*z 0*z 10)) +
      ((2*z 0*z 14 +
      -20*z 0*z 15) +
      (-h*z 0*z 16 +
      (6*h-6)/(s)*z 1*z 12))) +
      ((((-2*h-2*s+2)/(s)*z 2*z 8 +
      (h*s+h+3*s-1)/(s)*z 2*z 13) +
      ((4*h-4)/(s)*z 3*z 5 +
      (-2)/(h-1)*z 4*z 8)) +
      (((8)/(h-1)*z 4*z 9 +
      (-h^(3:ℕ)+2*h^(2:ℕ)+h*s-h)/(s*(h-1))*z 4*z 13) +
      ((4*h^(2:ℕ)+2*h*s-6*h+6*s+2)/(s*(h-1))*z 5*z 7 +
      (6*h^(2:ℕ)+2*h*s-10*h+6*s+4)/(s*(h-1))*z 5*z 11)))) +
      (((((12-12*h)/(s)*z 5*z 12 +
      (4*h^(2:ℕ)+4*h*s-4*h+10*s)/(s)*z 6*z 8) +
      (-36*z 6*z 9 +
      (-2*h^(3:ℕ)-2*h^(2:ℕ)*s+2*h^(2:ℕ)-8*h*s)/(s)*z 6*z 13)) +
      (((4*h^(2:ℕ)+4*h*s-4*h+4*s)/(s)*z 8*z 10 +
      -24*z 8*z 14) +
      (12*z 8*z 15 +
      9*h*z 8*z 16))) +
      (((-28*z 9*z 10 +
      16*z 9*z 14) +
      (-24*z 9*z 15 +
      -7*h*z 9*z 16)) +
      (((-2*h^(3:ℕ)-2*h^(2:ℕ)*s+2*h^(2:ℕ)-3*h*s)/(s)*z 10*z 13 +
      6*h*z 13*z 14) +
      (-4*h*z 13*z 15 +
      -2*h^(2:ℕ)*z 13*z 16)))))

theorem readM52 (z : V) :
    quad 0 z (source s u 52) =
      M52 h s z := by
  change quad 0 z (defect (metric s u) 0 1 (tx 0)) = _
  simp only [defect,Fin.sum_univ_three,dir_t,map_add,map_sub,
    readDt0_1_0 spec e,readDt1_0_0 spec e,quad_mul,quad_b,var_b,base_b,labelCoeff,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    readTL0_0 spec (h := h),readTL1_0 spec e,readTL2_0 spec e,readT1_0 spec e]
  simp [quad_b,var_b,base_b,cylinderPoint,cylinderPolynomials,Dt0_1_0,Dt1_0_0,TL0_0,TL1_0,TL2_0,M52,T1_0]
  have good : Check.Regular h s := regular spec e
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
