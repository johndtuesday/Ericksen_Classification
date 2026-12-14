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

theorem top_0_6 :
    rate a 0 * 3 * forceLin s u a z 6 + forceLin s u a (turn s u a z 0 0) 6 =
      topLin s u a z 0 6 := by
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

theorem top_0_7 :
    rate a 0 * 3 * forceLin s u a z 7 + forceLin s u a (turn s u a z 0 0) 7 =
      topLin s u a z 0 7 := by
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

theorem top_0_8 :
    rate a 0 * 3 * forceLin s u a z 8 + forceLin s u a (turn s u a z 0 0) 8 =
      topLin s u a z 0 8 := by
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

theorem top_0_9 :
    rate a 0 * 3 * forceLin s u a z 9 + forceLin s u a (turn s u a z 0 0) 9 =
      topLin s u a z 0 9 := by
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

theorem top_0_12 :
    rate a 0 * 3 * forceLin s u a z 12 + forceLin s u a (turn s u a z 0 0) 12 =
      topLin s u a z 0 12 := by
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

theorem top_0_16 :
    rate a 0 * 3 * forceLin s u a z 16 + forceLin s u a (turn s u a z 0 0) 16 =
      topLin s u a z 0 16 := by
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

theorem top_0_17 :
    rate a 0 * 3 * forceLin s u a z 17 + forceLin s u a (turn s u a z 0 0) 17 =
      topLin s u a z 0 17 := by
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

theorem top_0_26 :
    rate a 0 * 3 * forceLin s u a z 26 + forceLin s u a (turn s u a z 0 0) 26 =
      topLin s u a z 0 26 := by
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
