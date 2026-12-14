import AppendixJ.QuadMotion
import AppendixJ.QuadForce5
import AppendixJ.QuadForce8

namespace Ericksen.AppendixJ.Quadratic
open MvPolynomial Jet Section Pivot Normal
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "D3" => Fin 3 → ℂ
local notation "V" => Fin 17 → ℂ
variable {s u a : ℂ} (c : Chart s u a) (z : V)
include c

theorem at41 : Starts a (firstList (metric s u) 41)
    (fun w => quad a w (condition s u 34)) := by
  have f := Normal.forcing c.spec a
  change Starts a (condition s u 34) _
  refine ⟨?_,fun w => ?_,fun _ => rfl⟩
  · simp [condition,Jet.residual,top_base f,trans_base f,forceBase]
  · simp [condition,Jet.residual,top_lin c.spec f,trans_lin c.spec f,transportLin,
      forceLin,turn,gradientLin,rate,weight_value]
    ring

theorem transported (h : Quiet z) :
    quad a z (transport bx (second (metric s u) bx qx tx) 0 4) =
    a*(-2/Pivot.scale s u)*q5 a (gap s u) (Pivot.scale s u) z+
    (2/Pivot.scale s u)*q8 a (gap s u) (Pivot.scale s u) z := by
  have f := Normal.forcing c.spec a
  simp [transport,Fin.sum_univ_three,left,right,labelCoeff,quad_mul,quad_b,
    gradient_lin c.spec z f,gradientLin,base_b,cylinderPoint,cylinderPolynomials,
    h.x13,h.x16]
  simp [second,restore,show labelRatio (metric s u) = -Pivot.scale s u by rw [← scale_eq,neg_neg],
    force5 c.spec,force8 c.spec]
  ring

theorem top08 :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 0 8) =
    next s u a 0 3 (q8 a (gap s u) (Pivot.scale s u)) z + 2*a*
      q5 a (gap s u) (Pivot.scale s u) z := by
  have f := Normal.forcing c.spec a
  rw [as_derivative,radial_second _ _ (along f _) (grade_r _ _),shift_eq c.spec,f _ 8]
  simp only [next,polar,force8 c.spec,forceLin]
  simp [show (X (13 : Fin 17) : P) = qx 4 by rfl,dir_q,second,restore,
    show labelRatio (metric s u) = -Pivot.scale s u by rw [← scale_eq,neg_neg],force5 c.spec]
  have sn := sub_ne_zero.mpr c.spec.s1
  have un := sub_ne_zero.mpr c.spec.u1
  generalize q5 a (gap s u) (Pivot.scale s u) z = v
  unfold Pivot.scale
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg]
  have e : (s-1)*(s-1)⁻¹*((u-1)*(u-1)⁻¹) = 1 := by
    rw [mul_inv_cancel₀ sn,mul_inv_cancel₀ un,one_mul]
  linear_combination (2*a*v) * e

theorem top15 :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 1 5) =
    next s u a 1 3 (q5 a (gap s u) (Pivot.scale s u)) z - 2*
      q8 a (gap s u) (Pivot.scale s u) z := by
  have f := Normal.forcing c.spec a
  rw [as_derivative,radial_second _ _ (along f _) (grade_r _ _),shift_eq c.spec,f _ 5]
  simp only [next,polar,force5 c.spec,forceLin]
  simp [show (X (13 : Fin 17) : P) = qx 4 by rfl,dir_q,second,restore,
    show labelRatio (metric s u) = -Pivot.scale s u by rw [← scale_eq,neg_neg],force8 c.spec]
  have sn := sub_ne_zero.mpr c.spec.s1
  have un := sub_ne_zero.mpr c.spec.u1
  generalize q8 a (gap s u) (Pivot.scale s u) z = v
  unfold Pivot.scale
  field_simp
  ring


omit c in
theorem reduced5 (a m h : ℂ) : Reads (q5 a m h) (fun x => h*part5 a m x) := by
  intro w e
  simp [q5,part5,pr,e.x12,e.x13]
  ring

omit c in
theorem reduced8 (a m h : ℂ) : Reads (q8 a m h) (fun x => h*part8 a m x) := by
  intro w e
  simp [q8,part8,pr,e.x13,e.x14]
  ring

theorem read_extra : Reads (fun w => quad a w (condition s u 34)) (other a (gap s u)) := by
  intro w h
  have d := transfer (reduced8 a (gap s u) (Pivot.scale s u)) c.spec 3 0 (by decide)
    (motion0 (a:=a) c.spec) w h
  have b := transfer (reduced5 a (gap s u) (Pivot.scale s u)) c.spec 3 1 (by decide)
    (motion1 (a:=a) c.spec) w h
  simp only [condition,Jet.residual,scale_eq,map_add,map_smul,smul_eq_mul,
    transported c w h,top08 c,top15 c,d,b,reduced5 a _ _ w h,reduced8 a _ _ w h]
  have hn := c.h
  simp [act,other,rate]
  field_simp
  ring


end
end Ericksen.AppendixJ.Quadratic
