import AppendixJ.NormalFlow

namespace Ericksen.AppendixJ.Normal
open MvPolynomial Jet Section Pivot
noncomputable section
set_option maxHeartbeats 4600000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 240000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "D3" => Fin 3 → ℂ
local notation "V" => Fin 17 → ℂ

variable {s u a : ℂ} (spec : Angle.Simple s u) (f : Force s u a) (z : V)
include f

theorem trans_base (i k) :
    atC a (transport bx (second (metric s u) bx qx tx) i k) = 0 := by
  fin_cases i <;> fin_cases k <;> simp [transport,Fin.sum_univ_three,left,right,labelCoeff,
    gradient_base f,gradientBase,show ∀ j, atC a (bx j) =
      cylinderPoint a (Fin.castAdd 2 (Fin.castAdd 6 j)) from fun _ => at_X _ _,
    cylinderPoint,cylinderPolynomials]
  all_goals ring

include spec in
theorem trans_lin (i k) : varC a z (transport bx (second (metric s u) bx qx tx) i k) =
    transportLin s u a z i k := by
  have ne := sub_ne_zero.mpr spec.su
  have un := sub_ne_zero.mpr spec.u1
  fin_cases i <;> fin_cases k <;> simp [transport,Fin.sum_univ_three,left,right,labelCoeff,
    var_mul,gradient_base f,gradientBase,gradient_lin spec z f,gradientLin,transportLin,
    show ∀ j, atC a (bx j) = cylinderPoint a (Fin.castAdd 2 (Fin.castAdd 6 j)) from fun _ => at_X _ _,
    show ∀ j, varC a z (bx j) = z (Fin.castAdd 2 (Fin.castAdd 6 j)) from fun _ => var_X _ _ _,
    cylinderPoint,cylinderPolynomials]
  all_goals try field_simp (config := {maxDischargeDepth := 60}) [ne,un,spec.s0]
  all_goals
    generalize eq1 : s - u = g
    generalize eq2 : u - 1 = b
    have rs : s = g + (b + 1) := by linear_combination eq1 + eq2
    have ru : u = b + 1 := by linear_combination eq2
    try simp only [rs,ru]
    ring

theorem last_base (i k) : atC a (lastField (metric s u) bx qx tx i k) = 0 := by
  fin_cases i <;> fin_cases k <;>
    simp [lastField,terminal,top_base f,trans_base f,forceBase,rate]

theorem along (i) : radial a (rate a i) (spatial (metric s u) i) :=
  flow_radial f i (v := lastField (metric s u) bx qx tx i) (last_base f i)

end
end Ericksen.AppendixJ.Normal
