import AppendixJ.MinusTerminal
import AppendixJ.PencilLinear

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

theorem seed56 (a : ℂ) : TraceAt s u a 56 := by
  have f := Normal.forcing spec a
  change atC a (defect (metric s u) 1 2 (tx 0)) = 0 ∧
    ∀ z, varC a z (defect (metric s u) 1 2 (tx 0)) = _
  constructor
  · rw [defect,map_sub,map_sub,dir_t,dir_t,(split_radial a 0 (along f 1) (grade_last _ 2 0)).1,
      (split_radial a 0 (along f 2) (grade_last _ 1 0)).1]
    simp [last_base f,dir_t]
  intro z
  rw [defect,map_sub,map_sub,dir_t,dir_t,differentiate spec f z (grade_last _ 2 0) 1 (by simp),
    (split_radial a z (along f 2) (grade_last _ 1 0)).2,Quadratic.shift_eq spec]
  simp only [Fin.sum_univ_three,dir_t,map_add,var_mul,last_base f,mul_zero,add_zero,
    labelCoeff,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    end20 spec,end10 spec f]
  have h : varC a z (lastField (metric s u) bx qx tx 2 1) =
    Pencil.v21 (gap s u) (ratio s u) a z := Pencil.read_v21 (coordinates spec) a z
  have ne := sub_ne_zero.mpr spec.su
  have sn := sub_ne_zero.mpr spec.s1
  have un := sub_ne_zero.mpr spec.u1
  have nu := sub_ne_zero.mpr spec.u1.symm
  simp [rate,bx,at_X,cylinderPoint,cylinderPolynomials,move,Quadratic.shift,turn,
    bracketLin,gradientLin,terminalLin,weight_value,end20 spec,h,tail20,Pencil.v21,
    diff,slope,Pivot.scale,gap,ratio]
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
