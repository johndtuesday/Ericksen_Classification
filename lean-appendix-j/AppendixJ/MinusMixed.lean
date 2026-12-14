import AppendixJ.MinusProfile
import AppendixJ.NormalSix
import AppendixJ.NormalForcing

namespace Ericksen.AppendixJ.Minus
open MvPolynomial Jet Section Pivot Normal
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ
variable {s u a : ℂ}

variable (spec : Angle.Simple s u)
include spec

theorem seed52 (a : ℂ) : TraceAt s u a 52 := by
  have f := Normal.forcing spec a
  refine ⟨base52 f,fun z => ?_⟩
  change varC a z (defect (metric s u) 0 1 (tx 0)) = _
  have ne := sub_ne_zero.mpr spec.su
  have sn := sub_ne_zero.mpr spec.s1
  have un := sub_ne_zero.mpr spec.u1
  have nu := sub_ne_zero.mpr spec.u1.symm
  rw [variation52 spec f]
  simp [offset,move,turn,rate,bracketLin,gradientLin,terminalLin,weight_value,
    diff,slope,profile,Pivot.first,delta,Pivot.scale,gap,ratio]
  all_goals try field_simp (config := {maxDischargeDepth := 50}) [ne,sn,un,nu,spec.s0,spec.u0]
  all_goals
    generalize eq1 : s - u = g
    generalize eq2 : u - 1 = b
    have rs : s = g + (b + 1) := by linear_combination eq1 + eq2
    have ru : u = b + 1 := by linear_combination eq2
    try simp only [rs,ru]
    ring

theorem seed79 (a : ℂ) : TraceAt s u a 79 := by
  have f := Normal.forcing spec a
  refine ⟨base79 f,fun z => ?_⟩
  change varC a z (spatial (metric s u) 0 (condition s u 0)) = _
  have ne := sub_ne_zero.mpr spec.su
  have sn := sub_ne_zero.mpr spec.s1
  have un := sub_ne_zero.mpr spec.u1
  have nu := sub_ne_zero.mpr spec.u1.symm
  rw [variation79 spec f]
  simp [offset,move,turn,rate,bracketLin,gradientLin,terminalLin,weight_value,
    diff,slope,profile,Pivot.first,delta,Pivot.scale,gap,ratio]
  all_goals try field_simp (config := {maxDischargeDepth := 50}) [ne,sn,un,nu,spec.s0,spec.u0]
  all_goals
    generalize eq1 : s - u = g
    generalize eq2 : u - 1 = b
    have rs : s = g + (b + 1) := by linear_combination eq1 + eq2
    have ru : u = b + 1 := by linear_combination eq2
    try simp only [rs,ru]
    ring


end
end Ericksen.AppendixJ.Minus
