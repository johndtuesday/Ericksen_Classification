import AppendixJ.NormalBracket

namespace Ericksen.AppendixJ.Normal
open MvPolynomial Jet Section Pivot
noncomputable section
set_option maxHeartbeats 9000000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "D3" => Fin 3 → ℂ
local notation "V" => Fin 17 → ℂ
variable {s u : ℂ} (spec : Angle.Simple s u) (a : ℂ) (z : V)

theorem base_b (j) : atC a (bx j) = cylinderPoint a (Fin.castAdd 2 (Fin.castAdd 6 j)) :=
  at_X _ _
theorem var_b (j) : varC a z (bx j) = z (Fin.castAdd 2 (Fin.castAdd 6 j)) := var_X _ _ _

include spec

theorem force_lin0 (k : Fin 9) :
    varC a z (forceAt (metric s u) bx qx ⟨0+k.val,by omega⟩) =
      forceLin s u a z ⟨0+k.val,by omega⟩ := by
  have ne := sub_ne_zero.mpr spec.su
  have sn := sub_ne_zero.mpr spec.s1
  have un := sub_ne_zero.mpr spec.u1
  have nu := sub_ne_zero.mpr spec.u1.symm
  fin_cases k <;>
    dsimp [forceAt,pairAt,left,right,labelIndex,finProdFinEquiv,labelPart,transport,labelCoeff] <;>
    simp only [diff_add,diff_smul,diff_pair,Fin.sum_univ_three] <;>
    simp [map_smul,var_mul,base_b,var_b,bracket_lin spec,bracket_base,
      bracketBase,bracketLin,forceLin,cylinderPoint,cylinderPolynomials,
      show metric s u 0 = s from rfl, show metric s u 1 = 1 from rfl,
      show metric s u 2 = u from rfl,show ∀ x y : Fin 9 → P, diff x y 0 = 0 from by simp [diff]]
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
