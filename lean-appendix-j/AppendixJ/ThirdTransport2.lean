import AppendixJ.ThirdGradient1
import AppendixJ.ThirdGradient2
import AppendixJ.ThirdGradient3
import AppendixJ.ThirdSecond0
import AppendixJ.ThirdSecond1
import AppendixJ.ThirdSecond2

namespace Ericksen.AppendixJ.Third
open MvPolynomial Jet Section Pivot Normal Quadratic Transverse
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 380000
local notation "P" => Poly 17
local notation "V" => Fin 17 → ℂ
variable {s u m p a : ℂ}

def cTr1_3 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_cTr1_3 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (transport bx (second (metric s u) bx qx tx) 1 3) = cTr1_3 m p a x t b := by
  simp [transport,Fin.sum_univ_three,left,right,labelCoeff,cube_mul,cube_b,quad_b,base_b,var_b,
    cylinderPoint,cylinderPolynomials]
  try rw [show quad a (family a x t b) (second (metric s u) bx qx tx 0 3) = second0_12 m p a x t b from by rw [← dir_q]; exact get_second0_12 d a x t b]
  try rw [show quad a (family a x t b) (second (metric s u) bx qx tx 1 3) = second1_12 m p a x t b from by rw [← dir_q]; exact get_second1_12 d a x t b]
  try rw [show quad a (family a x t b) (second (metric s u) bx qx tx 2 3) = second2_12 m p a x t b from by rw [← dir_q]; exact get_second2_12 d a x t b]
  try simp only [second0_12, second1_12, second2_12, get_cG0_3 d, get_cG1_3 d, get_cG2_3 d, cG0_3, cG1_3, cG2_3]
  try simp [family]
  unfold cTr1_3
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]

def cTr1_1 (_m : ℂ) (_p : ℂ) (a : ℂ) (_x : ℂ) (t : ℂ) (b : ℂ) : ℂ :=
  2*a*t^2*b

theorem get_cTr1_1 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (transport bx (second (metric s u) bx qx tx) 1 1) = cTr1_1 m p a x t b := by
  simp [transport,Fin.sum_univ_three,left,right,labelCoeff,cube_mul,cube_b,quad_b,base_b,var_b,
    cylinderPoint,cylinderPolynomials]
  try rw [show quad a (family a x t b) (second (metric s u) bx qx tx 0 1) = second0_10 m p a x t b from by rw [← dir_q]; exact get_second0_10 d a x t b]
  try rw [show quad a (family a x t b) (second (metric s u) bx qx tx 1 1) = second1_10 m p a x t b from by rw [← dir_q]; exact get_second1_10 d a x t b]
  try rw [show quad a (family a x t b) (second (metric s u) bx qx tx 2 1) = second2_10 m p a x t b from by rw [← dir_q]; exact get_second2_10 d a x t b]
  try simp only [second0_10, second1_10, second2_10, get_cG0_1 d, get_cG1_1 d, get_cG2_1 d, cG0_1, cG1_1, cG2_1]
  try simp [family]
  unfold cTr1_1
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]
  all_goals ring

def cTr1_5 (_m : ℂ) (_p : ℂ) (_a : ℂ) (_x : ℂ) (_t : ℂ) (_b : ℂ) : ℂ :=
  0

theorem get_cTr1_5 (d : Pencil.Data s u m p) (a x t b : ℂ) :
    cube a (family a x t b) (transport bx (second (metric s u) bx qx tx) 1 5) = cTr1_5 m p a x t b := by
  simp [transport,Fin.sum_univ_three,left,right,labelCoeff,cube_mul,cube_b,quad_b,base_b,var_b,
    cylinderPoint,cylinderPolynomials]
  try rw [show quad a (family a x t b) (second (metric s u) bx qx tx 0 5) = second0_14 m p a x t b from by rw [← dir_q]; exact get_second0_14 d a x t b]
  try rw [show quad a (family a x t b) (second (metric s u) bx qx tx 1 5) = second1_14 m p a x t b from by rw [← dir_q]; exact get_second1_14 d a x t b]
  try rw [show quad a (family a x t b) (second (metric s u) bx qx tx 2 5) = second2_14 m p a x t b from by rw [← dir_q]; exact get_second2_14 d a x t b]
  try simp only [second0_14, second1_14, second2_14, get_cG0_5 d, get_cG1_5 d, get_cG2_5 d, cG0_5, cG1_5, cG2_5]
  try simp [family]
  unfold cTr1_5
  try simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg,← inv_pow]

end
end Ericksen.AppendixJ.Third
