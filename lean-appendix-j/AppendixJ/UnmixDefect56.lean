import AppendixJ.UnmixTerminal1_2_0
import AppendixJ.UnmixTerminal2_1_0
import AppendixJ.UnmixEndLinear0_0
import AppendixJ.UnmixEndLinear1_0
import AppendixJ.UnmixEndLinear2_0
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

def M56 (h s : ℂ) (z : V) : ℂ :=
      ((((((-4*h-4*s+4)/(s)*z 0*z 8 +
      (2*h^(2:ℕ)+2*h*s-2*h-6*s)/(s)*z 0*z 13) +
      ((h+s-1)/(s)*z 2*z 10 +
      (-5*h^(2:ℕ)-5*h*s+5*h+6*s)/(h*s)*z 2*z 14)) +
      (((-h-s+1)/(s)*z 2*z 15 +
      (h^(2:ℕ)+2*h*s-1)/(2*s)*z 2*z 16) +
      ((2-2*h)/(s)*z 3*z 3 +
      ((-2*s-2)/(s)*z 3*z 7 +
      (-4*h-2*s+2)/(s)*z 3*z 11)))) +
      ((((2)/(s)*z 4*z 4 +
      (6-6*h)/(s)*z 4*z 6) +
      ((-h+s+2)/(s)*z 4*z 10 +
      (-h-s)/(s)*z 4*z 14)) +
      (((-h-s)/(s)*z 4*z 15 +
      (-3*h^(3:ℕ)+6*h^(2:ℕ)-2*h*s-3*h)/(2*s*(h-1))*z 4*z 16) +
      ((4*h^(2:ℕ)-8*h+8*s+4)/(s)*z 6*z 6 +
      ((-2*h*s-2*h+27*s+2)/(s)*z 6*z 10 +
      -21*z 6*z 14))))) +
      ((((-z 6*z 15 +
      2*h*z 6*z 16) +
      ((-4*h^(2:ℕ)-4*h*s+4*h-20*s)/(s*(h-1))*z 7*z 7 +
      (-4*h^(2:ℕ)-6*h*s+2*h-38*s+2)/(s*(h-1))*z 7*z 11)) +
      (((8*h^(2:ℕ)+2*h*s-14*h+2*s+6)/(s*(h-1))*z 7*z 12 +
      (-6*h-6*s+6)/(s)*z 8*z 9) +
      ((2*h^(2:ℕ)+2*h*s-2*h+3*s)/(s)*z 8*z 13 +
      ((3*h^(2:ℕ)+3*h*s-3*h-6*s)/(s)*z 9*z 13 +
      12*z 10*z 10)))) +
      (((-16*z 10*z 14 +
      18*z 10*z 15) +
      (h*z 10*z 16 +
      ((-2*h^(2:ℕ)-2*h*s+2*h-18*s)/(s*(h-1))*z 11*z 11 +
      (8*h^(2:ℕ)+2*h*s-14*h+2*s+6)/(s*(h-1))*z 11*z 12))) +
      (((4-4*h)/(s)*z 12*z 12 +
      (-4*h^(3:ℕ)-2*h^(2:ℕ)*s+6*h^(2:ℕ)+3*h*s-2*h)/(2*s)*z 13*z 13) +
      (-6*z 14*z 14 +
      (-10*z 14*z 15 +
      3*h*z 14*z 16))))))

theorem readM56 (z : V) :
    quad 0 z (source s u 56) =
      M56 h s z := by
  change quad 0 z (defect (metric s u) 1 2 (tx 0)) = _
  simp only [defect,Fin.sum_univ_three,dir_t,map_add,map_sub,
    readDt1_2_0 spec e,readDt2_1_0 spec e,quad_mul,quad_b,var_b,base_b,labelCoeff,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    readTL0_0 spec (h := h),readTL1_0 spec e,readTL2_0 spec e]
  simp [quad_b,var_b,base_b,cylinderPoint,cylinderPolynomials,Dt1_2_0,Dt2_1_0,TL0_0,TL1_0,TL2_0,M56]
  have good : Check.Regular h s := regular spec e
  try simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_inv,inv_neg,one_mul,mul_one]
  unmixed_ring good z

end
end Ericksen.AppendixJ.Unmixed
