import AppendixJ.MinusScale
import AppendixJ.QuadExtra

namespace Ericksen.AppendixJ.Minus
open Quadratic MvPolynomial Jet Section Pivot Normal
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ
variable {s u a : ℂ}

variable (c : Domain s u a) (z : V)
include c

theorem transported (h13 : z 13 = 0) (h16 : z 16 = 0) :
    quad a z (transport bx (second (metric s u) bx qx tx) 0 4) =
    a*(-2/Pivot.scale s u)*Quadratic.q5 a (gap s u) (Pivot.scale s u) z+
    (2/Pivot.scale s u)*Quadratic.q8 a (gap s u) (Pivot.scale s u) z := by
  have f := Normal.forcing c.spec a
  simp [transport,Fin.sum_univ_three,left,right,labelCoeff,quad_mul,quad_b,
    gradient_lin c.spec z f,gradientLin,base_b,cylinderPoint,cylinderPolynomials,
    h13,h16]
  simp [second,restore,show labelRatio (metric s u) = -Pivot.scale s u by rw [← scale_eq,neg_neg],
    force5 c.spec,force8 c.spec]
  ring

theorem top08 :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 0 8) =
    Quadratic.next s u a 0 3 (Quadratic.q8 a (gap s u) (Pivot.scale s u)) z + 2*a*
      Quadratic.q5 a (gap s u) (Pivot.scale s u) z := by
  have f := Normal.forcing c.spec a
  rw [as_derivative,radial_second _ _ (along f _) (grade_r _ _),shift_eq c.spec,f _ 8]
  simp only [Quadratic.next,polar,force8 c.spec,forceLin]
  simp [show (X (13 : Fin 17) : P) = qx 4 by rfl,dir_q,second,restore,
    show labelRatio (metric s u) = -Pivot.scale s u by rw [← scale_eq,neg_neg],force5 c.spec]
  have sn := sub_ne_zero.mpr c.spec.s1
  have un := sub_ne_zero.mpr c.spec.u1
  generalize Quadratic.q5 a (gap s u) (Pivot.scale s u) z = v
  unfold Pivot.scale
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg]
  have e : (s-1)*(s-1)⁻¹*((u-1)*(u-1)⁻¹) = 1 := by
    rw [mul_inv_cancel₀ sn,mul_inv_cancel₀ un,one_mul]
  linear_combination (2*a*v) * e

theorem top15 :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 1 5) =
    Quadratic.next s u a 1 3 (Quadratic.q5 a (gap s u) (Pivot.scale s u)) z - 2*
      Quadratic.q8 a (gap s u) (Pivot.scale s u) z := by
  have f := Normal.forcing c.spec a
  rw [as_derivative,radial_second _ _ (along f _) (grade_r _ _),shift_eq c.spec,f _ 5]
  simp only [Quadratic.next,polar,force5 c.spec,forceLin]
  simp [show (X (13 : Fin 17) : P) = qx 4 by rfl,dir_q,second,restore,
    show labelRatio (metric s u) = -Pivot.scale s u by rw [← scale_eq,neg_neg],force8 c.spec]
  have sn := sub_ne_zero.mpr c.spec.s1
  have un := sub_ne_zero.mpr c.spec.u1
  generalize Quadratic.q8 a (gap s u) (Pivot.scale s u) z = v
  unfold Pivot.scale
  field_simp
  ring



theorem read41 (h13 : z 13 = 0) (h16 : z 16 = 0) :
    quad a z (condition s u 34) =
      a*(-2/Pivot.scale s u)*Quadratic.q5 a (gap s u) (Pivot.scale s u) z +
      (2/Pivot.scale s u)*Quadratic.q8 a (gap s u) (Pivot.scale s u) z +
      (-2/Pivot.scale s u)*(Quadratic.next s u a 0 3 (Quadratic.q8 a (gap s u) (Pivot.scale s u)) z +
        2*a*Quadratic.q5 a (gap s u) (Pivot.scale s u) z) +
      (-2/Pivot.scale s u)*(Quadratic.next s u a 1 3 (Quadratic.q5 a (gap s u) (Pivot.scale s u)) z -
        2*Quadratic.q8 a (gap s u) (Pivot.scale s u) z) := by
  simp only [condition,Jet.residual,scale_eq,map_add,map_smul,smul_eq_mul,
    Minus.transported c z h13 h16,Minus.top08 c,Minus.top15 c]

end
end Ericksen.AppendixJ.Minus
