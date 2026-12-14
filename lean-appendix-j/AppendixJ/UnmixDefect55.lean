import AppendixJ.UnmixTerminal0_2_1
import AppendixJ.UnmixTerminal2_0_1
import AppendixJ.UnmixEndLinear0_1
import AppendixJ.UnmixEndLinear1_1
import AppendixJ.UnmixEndLinear2_1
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

def M55 (h s : ℂ) (z : V) : ℂ :=
      ((((((-12*h-12*s+12)/(h*s)*z 0*z 5 +
      (16*h+16*s-16)/(h*s)*z 1*z 8) +
      ((-6*h-6*s+6)/(s)*z 1*z 13 +
      (4*h+4*s-4)/(h*s)*z 2*z 3)) +
      (((4*h+4*s-4)/(h*s)*z 2*z 7 +
      (4*h+4*s-4)/(h*s)*z 2*z 11) +
      ((-4*h^(2:ℕ)-4*h*s+4*h-52*s)/(h*s)*z 3*z 6 +
      (-84)/(h)*z 3*z 10))) +
      ((((40)/(h)*z 3*z 14 +
      (-48)/(h)*z 3*z 15) +
      (-14*z 3*z 16 +
      (4*h^(2:ℕ)+4*h*s-4*h-24*s)/(h*s*(h-1))*z 4*z 7)) +
      (((4*h^(2:ℕ)+4*h*s-4*h-24*s)/(h*s*(h-1))*z 4*z 11 +
      (4*h-4)/(h*s)*z 4*z 12) +
      ((-4*h-4*s+4)/(h*s)*z 5*z 8 +
      (-20*h-20*s+20)/(h*s)*z 5*z 9)))) +
      (((((8*h^(2:ℕ)+6*h*s-10*h+2*s+2)/(h*s)*z 5*z 13 +
      (88)/(h)*z 6*z 7) +
      ((60)/(h)*z 6*z 11 +
      (-8*h^(2:ℕ)+16*h-28*s-8)/(h*s)*z 6*z 12)) +
      (((44)/(h)*z 7*z 10 +
      (-12*h^(2:ℕ)+24*h+4*s-12)/(h*(h-1)^(2:ℕ))*z 7*z 14) +
      ((20)/(h)*z 7*z 15 +
      4*z 7*z 16))) +
      ((((-28)/(h)*z 10*z 11 +
      (-8*h^(2:ℕ)+16*h-28*s-8)/(h*s)*z 10*z 12) +
      ((24*h^(2:ℕ)-48*h+4*s+24)/(h*(h-1)^(2:ℕ))*z 11*z 14 +
      (-16)/(h)*z 11*z 15)) +
      ((-8*z 11*z 16 +
      (52)/(h)*z 12*z 14) +
      ((-28)/(h)*z 12*z 15 +
      -24*z 12*z 16)))))

theorem readM55 (z : V) :
    quad 0 z (source s u 55) =
      M55 h s z := by
  change quad 0 z (defect (metric s u) 0 2 (tx 1)) = _
  simp only [defect,Fin.sum_univ_three,dir_t,map_add,map_sub,
    readDt0_2_1 spec e,readDt2_0_1 spec e,quad_mul,quad_b,var_b,base_b,labelCoeff,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    readTL0_1 spec (h := h),readTL1_1 spec (h := h),readTL2_1 spec e]
  simp [quad_b,var_b,base_b,cylinderPoint,cylinderPolynomials,Dt0_2_1,Dt2_0_1,TL0_1,TL1_1,TL2_1,M55]
  have good : Check.Regular h s := regular spec e
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
