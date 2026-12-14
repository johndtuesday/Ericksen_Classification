import AppendixJ.EndptSeeds
import AppendixJ.MinusRadial
import AppendixJ.PolarZeros

namespace Ericksen.AppendixJ.Ends
open MvPolynomial Jet Section Pivot Normal Quadratic
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ

variable {s u a : ℂ} (spec : Angle.Simple s u)
include spec
theorem starts29 (a : ℂ) : Minus.Flat a (condition s u 22) := by
  have f := Normal.forcing spec a
  constructor
  · simp [condition,Jet.residual,top_base f,trans_base f,rate,forceBase]
  intro z
  have ne := sub_ne_zero.mpr spec.su
  have sn := sub_ne_zero.mpr spec.s1
  have un := sub_ne_zero.mpr spec.u1
  have nu := sub_ne_zero.mpr spec.u1.symm
  have e : -labelRatio (metric s u) = (s-1)/(u-1) := by
    rw [metric_ratio,show 1-u = -(u-1) by ring, div_neg,neg_neg]
  have b : (s-1)/(u-1) - 1 = (s-u)/(u-1) := by field_simp
  simp [condition,Jet.residual,trans_lin spec f,transportLin,top_lin spec f,
    turn,forceLin,gradientLin,bracketLin,weight_value,rate,e,b]
  all_goals try field_simp (config := {maxDischargeDepth := 50}) [ne,sn,un,nu,spec.s0,spec.u0]
  all_goals
    generalize eq1 : s - u = g
    generalize eq2 : u - 1 = b
    have rs : s = g + (b + 1) := by linear_combination eq1 + eq2
    have ru : u = b + 1 := by linear_combination eq2
    try simp only [rs,ru]
    ring

theorem starts145 (a : ℂ) : Minus.Flat a (Minus.source s u 145) :=
  Minus.flat_next (Normal.forcing spec a) (gradeRow29 _ _) (starts29 spec a) 0

theorem starts53 (a : ℂ) : Minus.Flat a (Minus.source s u 53) :=
  ⟨Polar.base53 (Normal.forcing spec a), Polar.flat53 spec (Normal.forcing spec a)⟩

end
end Ericksen.AppendixJ.Ends
