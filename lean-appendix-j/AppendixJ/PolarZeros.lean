import AppendixJ.PolarCorrection
import AppendixJ.QuadOrigin
namespace Ericksen.AppendixJ.Polar
open MvPolynomial Jet Section Pivot Normal Quadratic
noncomputable section
set_option maxHeartbeats 6400000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => Poly 17
local notation "V" => Fin 17 → ℂ
local notation "F" => Fin 7 → ℂ

variable {s u a : ℂ} (spec : Angle.Simple s u) (f : Force s u a)
include spec f

theorem flat35 (z : V) : varC a z (condition s u 28) = 0 := by
  have ne := sub_ne_zero.mpr spec.su
  have sn := sub_ne_zero.mpr spec.s1
  have un := sub_ne_zero.mpr spec.u1
  have nu := sub_ne_zero.mpr spec.u1.symm
  have m : (s-1)/(u-1) - 1 = (s-u)/(u-1) := by field_simp
  simp [condition,Jet.residual,scale_eq,top_lin spec f,forceLin,turn,bracketLin,
    gradientLin,rate,weight_value,Pivot.scale,m]
  all_goals try field_simp (config := {maxDischargeDepth := 30}) [ne,sn,un,nu,spec.s0,spec.u0]
  all_goals ring

omit spec in
theorem base53 : atC a (defect (metric s u) 0 1 (tx 1)) = 0 := by
  rw [defect,map_sub,map_sub,dir_t,dir_t,(split_radial a 0 (along f 0) (grade_last _ 1 1)).1,
    (split_radial a 0 (along f 1) (grade_last _ 0 1)).1]
  simp [last_base f,dir_t]

theorem flat53 (z : V) : varC a z (defect (metric s u) 0 1 (tx 1)) = 0 := by
  rw [defect,map_sub,map_sub,dir_t,dir_t,differentiate spec f z (grade_last _ 1 1) 0 (by simp),
    differentiate spec f z (grade_last _ 0 1) 1 (by simp)]
  simp only [Fin.sum_univ_three,dir_t,map_add,var_mul,last_base f,mul_zero,add_zero,
    labelCoeff,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    end01 spec f,end11 spec f]
  simp [rate,bx,at_X,cylinderPoint,cylinderPolynomials,end01 spec f,end11 spec f,
    move,turn,terminalLin,weight_value,bracketLin,gradientLin]
  all_goals ring

omit spec f in
theorem first_three {s u : ℝ} (c : Chart s u a) (i : Fin 214)
    (hi : i = 32 ∨ i = 35 ∨ i = 53) :
    corrected s u a (w s u a) i ∈ Section.vars 17 ^ 2 := by
  have ff := Normal.forcing c.spec a
  apply subtract_rows c
  · rcases hi with rfl|rfl|rfl
    · exact (at32 c.spec a).zero
    · change atC a (condition s u 28) = 0
      simp [condition,Jet.residual,top_base ff,forceBase,rate]
    · exact base53 ff
  · intro z _
    rcases hi with rfl|rfl|rfl
    · change varC a z (condition s u 25) = _
      simp [(at32 c.spec a).flat,differential,corrections]
    · change varC a z (condition s u 28) = _
      simp [flat35 c.spec ff,differential,corrections]
    · change varC a z (defect (metric s u) 0 1 (tx 1)) = _
      simp [flat53 c.spec ff,differential,corrections]

end
end Ericksen.AppendixJ.Polar
