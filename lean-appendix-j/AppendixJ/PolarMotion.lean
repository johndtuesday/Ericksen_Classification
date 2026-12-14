import AppendixJ.PolarCorrection
import AppendixJ.QuadPass
namespace Ericksen.AppendixJ.Polar
open MvPolynomial Jet Section Pivot Normal Quadratic
noncomputable section
set_option maxHeartbeats 6400000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => Poly 17
local notation "V" => Fin 17 → ℂ
local notation "F" => Fin 7 → ℂ

variable {s u a : ℂ}

theorem grade11 : dilation (condition s u 11) = (4:ℂ) • condition s u 11 := by
  simp only [condition,Jet.residual,map_add,dsmul,grade_top,grade_transport,smul_add,smul_comm (4:ℂ)]

theorem grade37 : dilation (condition s u 37) = (4:ℂ) • condition s u 37 := by
  simp only [condition,Jet.residual,map_add,dsmul,grade_top,grade_transport,smul_add,smul_comm (4:ℂ)]

variable (spec : Angle.Simple s u) (f : Force s u a) (z : V)
include spec f

theorem lin80 (h : z 4 = 0) :
    varC a z (spatial (metric s u) 1 (condition s u 0)) =
      differential (gap s u) (Pivot.scale s u) (ratio s u) u a 80 z := by
  have ne := sub_ne_zero.mpr spec.su
  have sn := sub_ne_zero.mpr spec.s1
  have un := sub_ne_zero.mpr spec.u1
  have nu := sub_ne_zero.mpr spec.u1.symm
  rw [differentiate spec f z (grade_first _ _) 1 (by simp),row7 spec f,row7 spec f]
  simp [move,turn,rate,bracketLin,gradientLin,terminalLin,weight_value,h,
    differential,corrections,response,Fin.sum_univ_succ,weights,
    profile,Pivot.first,delta,Pivot.scale,gap,ratio]
  all_goals try field_simp (config := {maxDischargeDepth := 30}) [ne,sn,un,nu,spec.s0,spec.u0]
  all_goals
    generalize eq1 : s - u = g
    generalize eq2 : u - 1 = b
    have rs : s = g + (b + 1) := by linear_combination eq1 + eq2
    have ru : u = b + 1 := by linear_combination eq2
    simp only [rs,ru]
    ring

theorem lin113 (h : z 4 = 0) :
    varC a z (spatial (metric s u) 1 (condition s u 11)) =
      differential (gap s u) (Pivot.scale s u) (ratio s u) u a 113 z := by
  have ne := sub_ne_zero.mpr spec.su
  have sn := sub_ne_zero.mpr spec.s1
  have un := sub_ne_zero.mpr spec.u1
  have nu := sub_ne_zero.mpr spec.u1.symm
  rw [differentiate spec f z grade11 1 (by simp),row18 spec f,row18 spec f]
  simp [move,turn,rate,bracketLin,gradientLin,terminalLin,weight_value,h,
    differential,corrections,response,Fin.sum_univ_succ,weights,
    profile,Pivot.first,delta,Pivot.scale,gap,ratio]
  all_goals try field_simp (config := {maxDischargeDepth := 30}) [ne,sn,un,nu,spec.s0,spec.u0]
  all_goals
    generalize eq1 : s - u = g
    generalize eq2 : u - 1 = b
    have rs : s = g + (b + 1) := by linear_combination eq1 + eq2
    have ru : u = b + 1 := by linear_combination eq2
    simp only [rs,ru]
    ring

omit spec f in
theorem split_profile {m h p : ℂ} (hp : p ≠ 0) (hn : p*a^2-1 ≠ 0)
    (identity : u*h*m = p+1) :
    p⁻¹*(-2*u*h*m*(p*a*h*z 16+p*a*(p*a^2-1)*z 14+(p*a^2-1)*z 12)) =
    differential m h p u a 192 z := by
  rw [show -2*u*h*m = -2*(p+1) by linear_combination -2*identity]
  simp [differential,corrections,response,Fin.sum_univ_succ,weights,profile,Pivot.first,delta]
  generalize ht : (p+1)/(p*a^2-1) = t
  rw [show p+1 = t*(p*a^2-1) by rw [← ht,div_mul_cancel₀ _ hn]]
  field_simp [hp]
  ring

omit spec f in
theorem lin192 (c : Chart s u a) :
    varC a z (spatial (metric s u) 2 (condition s u 37)) =
      differential (gap s u) (Pivot.scale s u) (ratio s u) u a 192 z := by
  have f := Normal.forcing c.spec a
  have lin (y : V) : varC a y (condition s u 37) =
      (ratio s u)⁻¹*profile a (gap s u) (Pivot.scale s u) (ratio s u) u y 4 := by
    rw [← row44 c.spec f y,← mul_assoc,inv_mul_cancel₀ c.p,one_mul]
  rw [(split_radial a z (along f 2) grade37).2,shift_eq c.spec,lin,lin]
  have e : u*Pivot.scale s u*gap s u = ratio s u+1 := by
    unfold Pivot.scale ratio gap
    field_simp [sub_ne_zero.mpr c.spec.u1,sub_ne_zero.mpr c.spec.su]
    ring
  rw [← split_profile z c.p c.minus e]
  simp [rate,profile,shift,turn,bracketLin,gradientLin,weight_value]

end
end Ericksen.AppendixJ.Polar
