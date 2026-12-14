import AppendixJ.NormalValues

namespace Ericksen.AppendixJ.Normal
open MvPolynomial Jet Section Pivot
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option synthInstance.maxHeartbeats 230000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "D3" => Fin 3 → ℂ
local notation "V" => Fin 17 → ℂ

variable {s u : ℂ} (spec : Angle.Simple s u) (a : ℂ) (z : V)

theorem bracket_base (s u : ℂ) (i k) :
    atC a (labelJet (metric s u) bx qx i k) = bracketBase a i k := by
  fin_cases i <;> fin_cases k <;>
    simp [labelJet,labelPart,labelSymbol,labelIndex,finProdFinEquiv,bracketBase,
      bx,qx,at_X,cylinderPoint,cylinderPolynomials] <;> ring

include spec in
theorem bracket_lin (i k) :
    varC a z (labelJet (metric s u) bx qx i k) = bracketLin s u a z i k := by
  have ne := sub_ne_zero.mpr spec.su
  have sn := sub_ne_zero.mpr spec.s1
  have un := sub_ne_zero.mpr spec.u1
  have nu := sub_ne_zero.mpr spec.u1.symm
  fin_cases i <;> fin_cases k <;>
    simp [labelJet,labelPart,labelSymbol,labelIndex,finProdFinEquiv,bracketLin,
      bx,qx,var_mul,var_X,at_X,cylinderPoint,cylinderPolynomials,metric_plus spec]
  all_goals try simp [metric_ratio,show metric s u 0 = s from rfl,
    show metric s u 1 = 1 from rfl,show metric s u 2 = u from rfl]
  all_goals try field_simp (config := {maxDischargeDepth := 30}) [ne,sn,un,nu,spec.s0,spec.u0]
  all_goals ring

end
end Ericksen.AppendixJ.Normal
