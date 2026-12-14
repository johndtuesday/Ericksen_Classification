import AppendixJ.NormalMotion

namespace Ericksen.AppendixJ.Normal
open MvPolynomial Jet Section Pivot
noncomputable section
set_option maxHeartbeats 5800000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "D3" => Fin 3 → ℂ
local notation "V" => Fin 17 → ℂ

variable {s u a : ℂ} (spec : Angle.Simple s u) (f : Force s u a) (z : V)
include spec f

theorem row79 (h : z 4 = 0) :
    varC a z (spatial (metric s u) 0 (condition s u 0)) =
      profile a (gap s u) (Pivot.scale s u) (ratio s u) u z 6 := by
  have ne := sub_ne_zero.mpr spec.su
  have sn := sub_ne_zero.mpr spec.s1
  have un := sub_ne_zero.mpr spec.u1
  have nu := sub_ne_zero.mpr spec.u1.symm
  rw [variation79 spec f]
  simp [offset,move,turn,rate,bracketLin,gradientLin,terminalLin,weight_value,h,
    profile,Pivot.first,delta,Pivot.scale,gap,ratio]
  all_goals try field_simp (config := {maxDischargeDepth := 30}) [ne,sn,un,nu,spec.s0,spec.u0]
  all_goals
    generalize eq1 : s - u = g
    generalize eq2 : u - 1 = b
    have rs : s = g + (b + 1) := by linear_combination eq1 + eq2
    have ru : u = b + 1 := by linear_combination eq2
    try simp only [rs,ru]
    ring

theorem row52 (h : z 4 = 0) :
    ratio s u * varC a z (defect (metric s u) 0 1 (tx 0)) =
      profile a (gap s u) (Pivot.scale s u) (ratio s u) u z 5 := by
  have ne := sub_ne_zero.mpr spec.su
  have sn := sub_ne_zero.mpr spec.s1
  have un := sub_ne_zero.mpr spec.u1
  have nu := sub_ne_zero.mpr spec.u1.symm
  rw [variation52 spec f]
  simp [move,turn,rate,bracketLin,gradientLin,terminalLin,weight_value,h,
    profile,Pivot.first,delta,Pivot.scale,gap,ratio]
  all_goals try field_simp (config := {maxDischargeDepth := 30}) [ne,sn,un,nu,spec.s0,spec.u0]
  all_goals
    generalize eq1 : s - u = g
    generalize eq2 : u - 1 = b
    have rs : s = g + (b + 1) := by linear_combination eq1 + eq2
    have ru : u = b + 1 := by linear_combination eq2
    try simp only [rs,ru]
    ring

omit spec in
theorem selected_base (i : Fin 7) (h : i ≠ 0) :
    atC a (firstList (metric s u) (selected i)) = 0 := by
  fin_cases i
  · exact (h rfl).elim
  · exact condition_base f 0 (by simp)
  · exact condition_base f 11 (by simp)
  · exact condition_base f 33 (by simp)
  · exact condition_base f 37 (by simp)
  · exact base52 f
  · exact base79 f

theorem selected_lin (i : Fin 7) (hi : i ≠ 0) (h : z 4 = 0) :
    weights (ratio s u) i * varC a z (firstList (metric s u) (selected i)) =
      profile a (gap s u) (Pivot.scale s u) (ratio s u) u z i := by
  fin_cases i
  · exact (hi rfl).elim
  · change 1 * varC a z (condition s u 0) = _
    rw [one_mul,row7 spec f,h,mul_zero,sub_zero]
    rfl
  · change 1 * varC a z (condition s u 11) = _
    rw [one_mul,row18 spec f,h,mul_zero,add_zero]
    rfl
  · exact row40 spec f z
  · exact row44 spec f z
  · exact row52 spec f z h
  · change 1 * varC a z (spatial (metric s u) 0 (condition s u 0)) = _
    rw [one_mul]
    exact row79 spec f z h

end
end Ericksen.AppendixJ.Normal
