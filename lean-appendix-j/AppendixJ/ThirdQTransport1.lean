import AppendixJ.ThirdSecond0
import AppendixJ.ThirdSecond1
import AppendixJ.ThirdSecond2
import AppendixJ.TransVelocity1
import AppendixJ.TransVelocity2
import AppendixJ.TransVelocity3
import AppendixJ.TransVelocity4
import AppendixJ.TransVelocity5
import AppendixJ.TransVelocity6
import AppendixJ.TransVelocity7
import AppendixJ.TransVelocity8

namespace Ericksen.AppendixJ.Third
open MvPolynomial Jet Section Pivot Normal Quadratic Transverse
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 380000
local notation "P" => Poly 17
local notation "V" => Fin 17 → ℂ
variable {s u m p a : ℂ}

def qTr1_1 (_m : ℂ) (_p : ℂ) (a : ℂ) (_x : ℂ) (t : ℂ) (_b : ℂ) : ℂ :=
  -a*t^2

theorem get_qTr1_1 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (transport bx (second (metric s u) bx qx tx) 1 1) = qTr1_1 m p a x t b := by
  have f := Normal.forcing d.spec a
  simp [transport,Fin.sum_univ_three,left,right,labelCoeff,quad_mul,quad_b,base_b,var_b,
    gradient_lin d.spec _ f,cylinderPoint,cylinderPolynomials]
  try simp only [read_l0_10 d a, read_l1_10 d a, read_l2_10 d a, l0_10, l1_10, l2_10]
  try simp [gradientLin,family]
  unfold qTr1_1
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def qTr1_5 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_qTr1_5 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    quad a (family a x t b) (transport bx (second (metric s u) bx qx tx) 1 5) = qTr1_5 m p a x t b := by
  have f := Normal.forcing d.spec a
  simp [transport,Fin.sum_univ_three,left,right,labelCoeff,quad_mul,quad_b,base_b,var_b,
    gradient_lin d.spec _ f,cylinderPoint,cylinderPolynomials]
  try simp only [read_l0_14 d a, read_l1_14 d a, read_l2_14 d a, l0_14, l1_14, l2_14]
  try simp [gradientLin,family]
  unfold qTr1_5
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]

end
end Ericksen.AppendixJ.Third
