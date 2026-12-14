import AppendixJ.NormalTransport
import AppendixJ.NormalBlock0
import AppendixJ.NormalBlock1
import AppendixJ.NormalBlock2
import AppendixJ.NormalBlock3

namespace Ericksen.AppendixJ.Normal
open MvPolynomial Jet Section Pivot
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "D3" => Fin 3 → ℂ
local notation "V" => Fin 17 → ℂ

variable {s u a : ℂ} (spec : Angle.Simple s u) (f : Force s u a) (z : V)
include spec f

theorem end00 :
    varC a z (lastField (metric s u) bx qx tx 0 0) = terminalLin s u a z 0 0 := by
  have ne := sub_ne_zero.mpr spec.su
  have sn := sub_ne_zero.mpr spec.s1
  have un := sub_ne_zero.mpr spec.u1
  have nu := sub_ne_zero.mpr spec.u1.symm
  have e : -labelRatio (metric s u) = (s-1)/(u-1) := by
    rw [metric_ratio,show 1-u = -(u-1) by ring, div_neg,neg_neg]
  have m : (s-1)/(u-1) - 1 = (s-u)/(u-1) := by field_simp
  dsimp only [lastField,terminal]
  simp only [map_add,map_smul,top_lin spec f,trans_lin spec f,top_0_7 spec,top_0_9 spec,top_0_17 spec,top_1_2 spec,top_1_4 spec]
  simp [smul_eq_mul,transportLin,topLin,terminalLin,e,m]
  all_goals try field_simp (config := {maxDischargeDepth := 30}) [ne,sn,un,nu,spec.s0,spec.u0]
  all_goals
    generalize eq1 : s - u = g
    generalize eq2 : u - 1 = b
    have rs : s = g + (b + 1) := by linear_combination eq1 + eq2
    have ru : u = b + 1 := by linear_combination eq2
    try simp only [rs,ru]
    ring

theorem end01 :
    varC a z (lastField (metric s u) bx qx tx 0 1) = terminalLin s u a z 0 1 := by
  have ne := sub_ne_zero.mpr spec.su
  have sn := sub_ne_zero.mpr spec.s1
  have un := sub_ne_zero.mpr spec.u1
  have nu := sub_ne_zero.mpr spec.u1.symm
  have e : -labelRatio (metric s u) = (s-1)/(u-1) := by
    rw [metric_ratio,show 1-u = -(u-1) by ring, div_neg,neg_neg]
  have m : (s-1)/(u-1) - 1 = (s-u)/(u-1) := by field_simp
  dsimp only [lastField,terminal]
  simp only [map_add,map_smul,top_lin spec f,trans_lin spec f,top_0_3 spec,top_0_7 spec,top_1_14 spec,top_0_17 spec]
  simp [smul_eq_mul,transportLin,topLin,terminalLin,e,m]
  all_goals try field_simp (config := {maxDischargeDepth := 30}) [ne,sn,un,nu,spec.s0,spec.u0]
  all_goals
    generalize eq1 : s - u = g
    generalize eq2 : u - 1 = b
    have rs : s = g + (b + 1) := by linear_combination eq1 + eq2
    have ru : u = b + 1 := by linear_combination eq2
    try simp only [rs,ru]
    ring

theorem end10 :
    varC a z (lastField (metric s u) bx qx tx 1 0) = terminalLin s u a z 1 0 := by
  have ne := sub_ne_zero.mpr spec.su
  have sn := sub_ne_zero.mpr spec.s1
  have un := sub_ne_zero.mpr spec.u1
  have nu := sub_ne_zero.mpr spec.u1.symm
  have e : -labelRatio (metric s u) = (s-1)/(u-1) := by
    rw [metric_ratio,show 1-u = -(u-1) by ring, div_neg,neg_neg]
  have m : (s-1)/(u-1) - 1 = (s-u)/(u-1) := by field_simp
  dsimp only [lastField,terminal]
  simp only [map_add,map_smul,top_lin spec f,trans_lin spec f,top_0_4 spec,top_1_9 spec,top_1_17 spec,top_0_26 spec]
  simp [smul_eq_mul,transportLin,topLin,terminalLin,e,m]
  all_goals try field_simp (config := {maxDischargeDepth := 30}) [ne,sn,un,nu,spec.s0,spec.u0]
  all_goals
    generalize eq1 : s - u = g
    generalize eq2 : u - 1 = b
    have rs : s = g + (b + 1) := by linear_combination eq1 + eq2
    have ru : u = b + 1 := by linear_combination eq2
    try simp only [rs,ru]
    ring

theorem end11 :
    varC a z (lastField (metric s u) bx qx tx 1 1) = terminalLin s u a z 1 1 := by
  have ne := sub_ne_zero.mpr spec.su
  have sn := sub_ne_zero.mpr spec.s1
  have un := sub_ne_zero.mpr spec.u1
  have nu := sub_ne_zero.mpr spec.u1.symm
  have e : -labelRatio (metric s u) = (s-1)/(u-1) := by
    rw [metric_ratio,show 1-u = -(u-1) by ring, div_neg,neg_neg]
  have m : (s-1)/(u-1) - 1 = (s-u)/(u-1) := by field_simp
  dsimp only [lastField,terminal]
  simp only [map_add,map_smul,top_lin spec f,trans_lin spec f,top_0_26 spec,top_1_17 spec]
  simp [smul_eq_mul,transportLin,topLin,terminalLin,e,m]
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
