import AppendixJ.MinusProfile
import AppendixJ.NormalForcing
import AppendixJ.NormalFlow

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

theorem lower0 (a : ℂ) : TraceAt s u a 0 := by
  have f := Normal.forcing spec a
  change atC a (lower (labelRatio (metric s u)) (forceAt (metric s u) bx qx) tx 0) = 0 ∧
    ∀ z, varC a z (lower (labelRatio (metric s u)) (forceAt (metric s u) bx qx) tx 0) = _
  have ne := sub_ne_zero.mpr spec.su
  have sn := sub_ne_zero.mpr spec.s1
  have un := sub_ne_zero.mpr spec.u1
  have nu := sub_ne_zero.mpr spec.u1.symm
  constructor
  · simp [lower,lowerIndex,curlRows,pairAt,symbolCurl,left,right,labelIndex,finProdFinEquiv,labelSymbol,
      restore,force_base f,forceBase,tx,at_X,cylinderPoint,cylinderPolynomials]

  intro z
  simp [lower,lowerIndex,curlRows,pairAt,symbolCurl,left,right,labelIndex,finProdFinEquiv,labelSymbol,
    restore,tx,var_X,f z,forceLin,diff,slope,gap,metric_ratio]
  all_goals try field_simp (config := {maxDischargeDepth := 50}) [ne,sn,un,nu,spec.s0,spec.u0]
  all_goals
    generalize eq1 : s - u = g
    generalize eq2 : u - 1 = b
    have rs : s = g + (b + 1) := by linear_combination eq1 + eq2
    have ru : u = b + 1 := by linear_combination eq2
    try simp only [rs,ru]
    ring

theorem lower3 (a : ℂ) : TraceAt s u a 3 := by
  have f := Normal.forcing spec a
  change atC a (lower (labelRatio (metric s u)) (forceAt (metric s u) bx qx) tx 6) = 0 ∧
    ∀ z, varC a z (lower (labelRatio (metric s u)) (forceAt (metric s u) bx qx) tx 6) = _
  have ne := sub_ne_zero.mpr spec.su
  have sn := sub_ne_zero.mpr spec.s1
  have un := sub_ne_zero.mpr spec.u1
  have nu := sub_ne_zero.mpr spec.u1.symm
  constructor
  · simp [lower,lowerIndex,curlRows,pairAt,symbolCurl,left,right,labelIndex,finProdFinEquiv,labelSymbol,
      restore,force_base f,forceBase,tx,at_X,cylinderPoint,cylinderPolynomials]

  intro z
  simp [lower,lowerIndex,curlRows,pairAt,symbolCurl,left,right,labelIndex,finProdFinEquiv,labelSymbol,
    restore,tx,var_X,f z,forceLin,diff,slope,gap,metric_ratio]
  all_goals try field_simp (config := {maxDischargeDepth := 50}) [ne,sn,un,nu,spec.s0,spec.u0]
  all_goals
    generalize eq1 : s - u = g
    generalize eq2 : u - 1 = b
    have rs : s = g + (b + 1) := by linear_combination eq1 + eq2
    have ru : u = b + 1 := by linear_combination eq2
    try simp only [rs,ru]
    ring

theorem lower5 (a : ℂ) : TraceAt s u a 5 := by
  have f := Normal.forcing spec a
  change atC a (lower (labelRatio (metric s u)) (forceAt (metric s u) bx qx) tx 8) = 0 ∧
    ∀ z, varC a z (lower (labelRatio (metric s u)) (forceAt (metric s u) bx qx) tx 8) = _
  have ne := sub_ne_zero.mpr spec.su
  have sn := sub_ne_zero.mpr spec.s1
  have un := sub_ne_zero.mpr spec.u1
  have nu := sub_ne_zero.mpr spec.u1.symm
  constructor
  · simp [lower,lowerIndex,curlRows,pairAt,symbolCurl,left,right,labelIndex,finProdFinEquiv,labelSymbol,
      restore,force_base f,forceBase,tx,at_X,cylinderPoint,cylinderPolynomials]

  intro z
  simp [lower,lowerIndex,curlRows,pairAt,symbolCurl,left,right,labelIndex,finProdFinEquiv,labelSymbol,
    restore,tx,var_X,f z,forceLin,diff,slope,gap,metric_ratio]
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
