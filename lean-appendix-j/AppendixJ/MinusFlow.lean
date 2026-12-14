import AppendixJ.MinusRadial
import AppendixJ.QuadPass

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

theorem seed178 (a : ℂ) : TraceAt s u a 178 := by
  have f := Normal.forcing spec a
  have h (x : V) : varC a x (condition s u 33) = diff s u a x 40 :=
    (seed40 spec a).2 x
  change atC a (spatial (metric s u) 0 (condition s u 33)) = 0 ∧
    ∀ z, varC a z (spatial (metric s u) 0 (condition s u 33)) = _
  constructor
  · rw [(split_radial a 0 (along f 0) (grade33 _ _)).1,condition_base f 33 (by decide),mul_zero]
  intro z
  rw [(split_radial a z (along f 0) (grade33 _ _)).2,Quadratic.shift_eq spec,h,h]
  have ne := sub_ne_zero.mpr spec.su
  have sn := sub_ne_zero.mpr spec.s1
  have un := sub_ne_zero.mpr spec.u1
  have nu := sub_ne_zero.mpr spec.u1.symm
  simp [rate,diff,slope,Quadratic.shift,turn,bracketLin,gradientLin,weight_value,
    Pivot.scale,gap,ratio]
  all_goals try field_simp (config := {maxDischargeDepth := 50}) [ne,sn,un,nu,spec.s0,spec.u0]
  all_goals
    generalize eq1 : s - u = g
    generalize eq2 : u - 1 = b
    have rs : s = g + (b + 1) := by linear_combination eq1 + eq2
    have ru : u = b + 1 := by linear_combination eq2
    try simp only [rs,ru]
    ring

theorem seed179 (a : ℂ) : TraceAt s u a 179 := by
  have f := Normal.forcing spec a
  have h (x : V) : varC a x (condition s u 33) = diff s u a x 40 :=
    (seed40 spec a).2 x
  change atC a (spatial (metric s u) 1 (condition s u 33)) = 0 ∧
    ∀ z, varC a z (spatial (metric s u) 1 (condition s u 33)) = _
  constructor
  · rw [(split_radial a 0 (along f 1) (grade33 _ _)).1,condition_base f 33 (by decide),mul_zero]
  intro z
  rw [(split_radial a z (along f 1) (grade33 _ _)).2,Quadratic.shift_eq spec,h,h]
  have ne := sub_ne_zero.mpr spec.su
  have sn := sub_ne_zero.mpr spec.s1
  have un := sub_ne_zero.mpr spec.u1
  have nu := sub_ne_zero.mpr spec.u1.symm
  simp [rate,diff,slope,Quadratic.shift,turn,bracketLin,gradientLin,weight_value,
    Pivot.scale,gap,ratio]
  all_goals try field_simp (config := {maxDischargeDepth := 50}) [ne,sn,un,nu,spec.s0,spec.u0]
  all_goals
    generalize eq1 : s - u = g
    generalize eq2 : u - 1 = b
    have rs : s = g + (b + 1) := by linear_combination eq1 + eq2
    have ru : u = b + 1 := by linear_combination eq2
    try simp only [rs,ru]
    ring

theorem seed192 (a : ℂ) : TraceAt s u a 192 := by
  have f := Normal.forcing spec a
  have h (x : V) : varC a x (condition s u 37) = diff s u a x 44 :=
    (seed44 spec a).2 x
  change atC a (spatial (metric s u) 2 (condition s u 37)) = 0 ∧
    ∀ z, varC a z (spatial (metric s u) 2 (condition s u 37)) = _
  constructor
  · rw [(split_radial a 0 (along f 2) (grade37 _ _)).1,condition_base f 37 (by decide),mul_zero]
  intro z
  rw [(split_radial a z (along f 2) (grade37 _ _)).2,Quadratic.shift_eq spec,h,h]
  simp [rate,diff,slope,Quadratic.shift,turn,bracketLin,gradientLin,weight_value,
    Pivot.scale,gap,ratio]


end
end Ericksen.AppendixJ.Minus
