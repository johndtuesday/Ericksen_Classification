import AppendixJ.MinusProfile
import AppendixJ.MinusTerminal
import AppendixJ.PencilLinear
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

/-- The seed has a nonzero first variation. It is the derivative of
the seed in direction 2 that has zero first variation. -/
theorem variation46 (a : ℂ) (z : V) : varC a z (condition s u 39) =
    a*Pivot.scale s u*z 16 - 2*a^2*z 3 + (6*a^2-2*gap s u)*z 11 + 4*a^2*z 12 -
    2*a*z 6 - 4*a*z 10 - 2*a*z 14 + 2*a*z 15 - 2*gap s u*(a*z 4+z 7) := by
  have f := Normal.forcing spec a
  have ne := sub_ne_zero.mpr spec.su
  have sn := sub_ne_zero.mpr spec.s1
  have un := sub_ne_zero.mpr spec.u1
  have nu := sub_ne_zero.mpr spec.u1.symm
  have e : -labelRatio (metric s u) = (s-1)/(u-1) := by
    rw [metric_ratio,show 1-u = -(u-1) by ring, div_neg,neg_neg]
  have b : (s-1)/(u-1) - 1 = (s-u)/(u-1) := by field_simp
  dsimp only [condition,Jet.residual]
  simp only [map_add,map_smul,top_lin spec f,trans_lin spec f,top_0_4 spec,top_1_9 spec,
    top_1_17 spec,top_0_26 spec]
  simp [topLin,transportLin,turn,forceLin,gradientLin,bracketLin,
    weight_value,rate,e,b,gap,Pivot.scale]
  all_goals try field_simp (config := {maxDischargeDepth := 50}) [ne,sn,un,nu,spec.s0,spec.u0]
  all_goals
    generalize eq1 : s - u = g
    generalize eq2 : u - 1 = b
    have rs : s = g + (b + 1) := by linear_combination eq1 + eq2
    have ru : u = b + 1 := by linear_combination eq2
    try simp only [rs,ru]
    ring


theorem flat198 (a : ℂ) : Flat a (spatial (metric s u) 2 (condition s u 39)) := by
  have f := Normal.forcing spec a
  have g : dilation (condition s u 39) = (4:ℂ) • condition s u 39 := by
    simp only [condition,Jet.residual,map_add,dsmul,grade_top,grade_transport,smul_add,smul_comm (4:ℂ)]
  constructor
  · rw [(split_radial a 0 (along f 2) g).1]; simp [rate]
  intro z
  rw [(split_radial a z (along f 2) g).2,Quadratic.shift_eq spec,variation46 spec,variation46 spec]
  have ne := sub_ne_zero.mpr spec.su
  have sn := sub_ne_zero.mpr spec.s1
  have un := sub_ne_zero.mpr spec.u1
  have nu := sub_ne_zero.mpr spec.u1.symm
  simp [Quadratic.shift,turn,rate,bracketLin,gradientLin,weight_value,end20 spec,
    Pencil.read_v21 (coordinates spec),tail20,Pencil.v21,gap,Pivot.scale,ratio]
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
