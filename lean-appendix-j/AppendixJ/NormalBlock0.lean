import AppendixJ.NormalTurn

namespace Ericksen.AppendixJ.Normal
open MvPolynomial Jet Section Pivot
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "D3" => Fin 3 → ℂ
local notation "V" => Fin 17 → ℂ
variable {s u : ℂ} (spec : Angle.Simple s u) (a : ℂ) (z : V)

include spec

theorem top_0_0 :
    rate a 0 * 3 * forceLin s u a z 0 + forceLin s u a (turn s u a z 0 0) 0 =
      topLin s u a z 0 0 := by
  have ne := sub_ne_zero.mpr spec.su
  have sn := sub_ne_zero.mpr spec.s1
  have un := sub_ne_zero.mpr spec.u1
  have nu := sub_ne_zero.mpr spec.u1.symm
  simp [turn,rate,forceLin,topLin,gradientLin,bracketLin,weight_value]
  all_goals try field_simp (config := {maxDischargeDepth := 30}) [ne,sn,un,nu,spec.s0,spec.u0]
  all_goals
    generalize eq1 : s - u = g
    generalize eq2 : u - 1 = b
    have rs : s = g + (b + 1) := by linear_combination eq1 + eq2
    have ru : u = b + 1 := by linear_combination eq2
    try simp only [rs,ru]
    ring

theorem top_0_2 :
    rate a 0 * 3 * forceLin s u a z 2 + forceLin s u a (turn s u a z 0 0) 2 =
      topLin s u a z 0 2 := by
  have ne := sub_ne_zero.mpr spec.su
  have sn := sub_ne_zero.mpr spec.s1
  have un := sub_ne_zero.mpr spec.u1
  have nu := sub_ne_zero.mpr spec.u1.symm
  simp [turn,rate,forceLin,topLin,gradientLin,bracketLin,weight_value]
  all_goals try field_simp (config := {maxDischargeDepth := 30}) [ne,sn,un,nu,spec.s0,spec.u0]
  all_goals
    generalize eq1 : s - u = g
    generalize eq2 : u - 1 = b
    have rs : s = g + (b + 1) := by linear_combination eq1 + eq2
    have ru : u = b + 1 := by linear_combination eq2
    try simp only [rs,ru]
    ring

theorem top_0_3 :
    rate a 0 * 3 * forceLin s u a z 3 + forceLin s u a (turn s u a z 0 0) 3 =
      topLin s u a z 0 3 := by
  have ne := sub_ne_zero.mpr spec.su
  have sn := sub_ne_zero.mpr spec.s1
  have un := sub_ne_zero.mpr spec.u1
  have nu := sub_ne_zero.mpr spec.u1.symm
  simp [turn,rate,forceLin,topLin,gradientLin,bracketLin,weight_value]
  all_goals try field_simp (config := {maxDischargeDepth := 30}) [ne,sn,un,nu,spec.s0,spec.u0]
  all_goals
    generalize eq1 : s - u = g
    generalize eq2 : u - 1 = b
    have rs : s = g + (b + 1) := by linear_combination eq1 + eq2
    have ru : u = b + 1 := by linear_combination eq2
    try simp only [rs,ru]
    ring

theorem top_0_4 :
    rate a 0 * 3 * forceLin s u a z 4 + forceLin s u a (turn s u a z 0 0) 4 =
      topLin s u a z 0 4 := by
  have ne := sub_ne_zero.mpr spec.su
  have sn := sub_ne_zero.mpr spec.s1
  have un := sub_ne_zero.mpr spec.u1
  have nu := sub_ne_zero.mpr spec.u1.symm
  simp [turn,rate,forceLin,topLin,gradientLin,bracketLin,weight_value]
  all_goals try field_simp (config := {maxDischargeDepth := 30}) [ne,sn,un,nu,spec.s0,spec.u0]
  all_goals
    generalize eq1 : s - u = g
    generalize eq2 : u - 1 = b
    have rs : s = g + (b + 1) := by linear_combination eq1 + eq2
    have ru : u = b + 1 := by linear_combination eq2
    try simp only [rs,ru]
    ring

end
end Ericksen.AppendixJ.Normal
