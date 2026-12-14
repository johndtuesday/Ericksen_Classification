import AppendixJ.NormalTransport
import AppendixJ.NormalBlock0
import AppendixJ.NormalBlock1
import AppendixJ.NormalBlock2
import AppendixJ.NormalBlock3

namespace Ericksen.AppendixJ.Normal
open MvPolynomial Jet Section Pivot
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "D3" => Fin 3 → ℂ
local notation "V" => Fin 17 → ℂ

def condition (s u : ℂ) (k : Fin 45) : P :=
  let d := metric s u
  let E := second d bx qx tx
  Jet.residual (labelRatio d) (top d bx qx E) (transport bx E) k

theorem grade_first (s u : ℂ) :
    dilation (condition s u 0) = (4:ℂ) • condition s u 0 := by
  simp only [condition,Jet.residual,map_add,dsmul,grade_top,smul_add,smul_comm (4:ℂ)]

variable {s u a : ℂ} (spec : Angle.Simple s u) (f : Force s u a) (z : V)
include f

theorem condition_base (i : Fin 45) (hi : i = 0 ∨ i = 11 ∨ i = 33 ∨ i = 37) :
    atC a (condition s u i) = 0 := by
  rcases hi with rfl|rfl|rfl|rfl <;>
    simp [condition,Jet.residual,top_base f,trans_base f,rate,forceBase]
  ring

include spec

theorem row7 :
    varC a z (condition s u 0) =
      profile a (gap s u) (Pivot.scale s u) (ratio s u) u z 1 - 8*a*gap s u*z 4 := by
  have ne := sub_ne_zero.mpr spec.su
  have sn := sub_ne_zero.mpr spec.s1
  have un := sub_ne_zero.mpr spec.u1
  have nu := sub_ne_zero.mpr spec.u1.symm
  have e : -labelRatio (metric s u) = (s-1)/(u-1) := by
    rw [metric_ratio,show 1-u = -(u-1) by ring, div_neg,neg_neg]
  have m : (s-1)/(u-1) - 1 = (s-u)/(u-1) := by field_simp
  dsimp only [condition,Jet.residual]
  simp only [map_add,map_smul,top_lin spec f,trans_lin spec f,top_0_6 spec,top_0_2 spec,top_0_4 spec]
  simp [smul_eq_mul,transportLin,topLin,profile,Pivot.first,delta,ratio,Pivot.scale,gap,e,m]
  all_goals try field_simp (config := {maxDischargeDepth := 30}) [ne,sn,un,nu,spec.s0,spec.u0]
  all_goals
    generalize eq1 : s - u = g
    generalize eq2 : u - 1 = b
    have rs : s = g + (b + 1) := by linear_combination eq1 + eq2
    have ru : u = b + 1 := by linear_combination eq2
    try simp only [rs,ru]
    ring

theorem row18 :
    varC a z (condition s u 11) =
      profile a (gap s u) (Pivot.scale s u) (ratio s u) u z 2 + 16*a^2*gap s u*z 4 := by
  have ne := sub_ne_zero.mpr spec.su
  have sn := sub_ne_zero.mpr spec.s1
  have un := sub_ne_zero.mpr spec.u1
  have nu := sub_ne_zero.mpr spec.u1.symm
  have e : -labelRatio (metric s u) = (s-1)/(u-1) := by
    rw [metric_ratio,show 1-u = -(u-1) by ring, div_neg,neg_neg]
  have m : (s-1)/(u-1) - 1 = (s-u)/(u-1) := by field_simp
  dsimp only [condition,Jet.residual]
  simp only [map_add,map_smul,top_lin spec f,trans_lin spec f,top_1_6 spec,top_1_2 spec,top_1_4 spec]
  simp [smul_eq_mul,transportLin,topLin,profile,Pivot.first,delta,ratio,Pivot.scale,gap,e,m]
  all_goals try field_simp (config := {maxDischargeDepth := 30}) [ne,sn,un,nu,spec.s0,spec.u0]
  all_goals
    generalize eq1 : s - u = g
    generalize eq2 : u - 1 = b
    have rs : s = g + (b + 1) := by linear_combination eq1 + eq2
    have ru : u = b + 1 := by linear_combination eq2
    try simp only [rs,ru]
    ring

theorem row40 :
    ratio s u * varC a z (condition s u 33) =
      profile a (gap s u) (Pivot.scale s u) (ratio s u) u z 3 := by
  have ne := sub_ne_zero.mpr spec.su
  have sn := sub_ne_zero.mpr spec.s1
  have un := sub_ne_zero.mpr spec.u1
  have nu := sub_ne_zero.mpr spec.u1.symm
  dsimp only [condition,Jet.residual]
  simp only [map_add,map_smul,top_lin spec f,trans_lin spec f,top_0_0 spec,top_0_8 spec,top_1_1 spec]
  simp [smul_eq_mul,transportLin,topLin,profile,Pivot.first,delta,ratio,Pivot.scale,gap]
  all_goals try field_simp (config := {maxDischargeDepth := 30}) [ne,sn,un,nu,spec.s0,spec.u0]
  all_goals
    generalize eq1 : s - u = g
    generalize eq2 : u - 1 = b
    have rs : s = g + (b + 1) := by linear_combination eq1 + eq2
    have ru : u = b + 1 := by linear_combination eq2
    try simp only [rs,ru]
    ring

theorem row44 :
    ratio s u * varC a z (condition s u 37) =
      profile a (gap s u) (Pivot.scale s u) (ratio s u) u z 4 := by
  have ne := sub_ne_zero.mpr spec.su
  have sn := sub_ne_zero.mpr spec.s1
  have un := sub_ne_zero.mpr spec.u1
  have nu := sub_ne_zero.mpr spec.u1.symm
  dsimp only [condition,Jet.residual]
  simp only [map_add,map_smul,top_lin spec f,trans_lin spec f,top_0_16 spec,top_0_12 spec,top_2_14 spec]
  simp [smul_eq_mul,transportLin,topLin,profile,Pivot.first,delta,ratio,Pivot.scale,gap]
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
