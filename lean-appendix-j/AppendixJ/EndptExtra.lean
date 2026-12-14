import AppendixJ.MinusRadial
import AppendixJ.QuadForce5
import AppendixJ.QuadForce8
import AppendixJ.QuadPass

namespace Ericksen.AppendixJ.Ends
open MvPolynomial Jet Section Pivot Normal Quadratic
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 300000
local notation "P" => MvPolynomial (Fin 17) ℂ
local notation "V" => Fin 17 → ℂ

def form41 (s u : ℂ) (z : V) :=
  let h := Pivot.scale s u
  let m := gap s u
  let A := Quadratic.q5 0 m h
  let B := Quadratic.q8 0 m h
  2*z 0*z 13 + z 2*z 16 + 2/h*B z +
    (-2/h)*Quadratic.next s u 0 0 3 B z +
    (-2/h)*(Quadratic.next s u 0 1 3 A z - 2*B z)

variable {s u a : ℂ} (spec : Angle.Simple s u)
include spec

theorem top08 (a : ℂ) (z : V) :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 0 8) =
    Quadratic.next s u a 0 3 (Quadratic.q8 a (gap s u) (Pivot.scale s u)) z + 2*a*
      Quadratic.q5 a (gap s u) (Pivot.scale s u) z := by
  have f := Normal.forcing spec a
  rw [as_derivative,radial_second _ _ (along f _) (grade_r _ _),shift_eq spec,f _ 8]
  simp only [Quadratic.next,polar,force8 spec,forceLin]
  simp [show (X (13 : Fin 17) : P) = qx 4 by rfl,dir_q,second,restore,
    show labelRatio (metric s u) = -Pivot.scale s u by rw [← scale_eq,neg_neg],force5 spec]
  have sn := sub_ne_zero.mpr spec.s1
  have un := sub_ne_zero.mpr spec.u1
  generalize Quadratic.q5 a (gap s u) (Pivot.scale s u) z = v
  unfold Pivot.scale
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,inv_neg]
  have e : (s-1)*(s-1)⁻¹*((u-1)*(u-1)⁻¹) = 1 := by
    rw [mul_inv_cancel₀ sn,mul_inv_cancel₀ un,one_mul]
  linear_combination (2*a*v) * e

theorem top15 (a : ℂ) (z : V) :
    quad a z (top (metric s u) bx qx (second (metric s u) bx qx tx) 1 5) =
    Quadratic.next s u a 1 3 (Quadratic.q5 a (gap s u) (Pivot.scale s u)) z - 2*
      Quadratic.q8 a (gap s u) (Pivot.scale s u) z := by
  have f := Normal.forcing spec a
  rw [as_derivative,radial_second _ _ (along f _) (grade_r _ _),shift_eq spec,f _ 5]
  simp only [Quadratic.next,polar,force5 spec,forceLin]
  simp [show (X (13 : Fin 17) : P) = qx 4 by rfl,dir_q,second,restore,
    show labelRatio (metric s u) = -Pivot.scale s u by rw [← scale_eq,neg_neg],force8 spec]
  have sn := sub_ne_zero.mpr spec.s1
  have un := sub_ne_zero.mpr spec.u1
  generalize Quadratic.q8 a (gap s u) (Pivot.scale s u) z = v
  unfold Pivot.scale
  field_simp
  ring




theorem transport41 (z : V) :
    quad 0 z (transport bx (second (metric s u) bx qx tx) 0 4) =
    2*z 0*z 13 + z 2*z 16 + 2/Pivot.scale s u*Quadratic.q8 0 (gap s u) (Pivot.scale s u) z := by
  have f := Normal.forcing spec 0
  simp [transport,Fin.sum_univ_three,left,right,labelCoeff,quad_mul,quad_b,var_b,
    gradient_lin spec z f,gradientLin,base_b,cylinderPoint,cylinderPolynomials]
  simp [second,restore,show labelRatio (metric s u) = -Pivot.scale s u by rw [← scale_eq,neg_neg],
    force8 spec]
  ring

theorem starts41 : Starts 0 (Minus.source s u 41) (form41 s u) := by
  have h := Minus.flat34 spec 0
  refine ⟨h.1,h.2,?_⟩
  intro z
  change quad 0 z (condition s u 34) = _
  simp only [condition,Jet.residual,scale_eq,map_add,map_smul,smul_eq_mul,
    transport41 spec z,top08 spec,top15 spec,form41,mul_zero,zero_mul,add_zero]

theorem starts181 : Starts 0 (Minus.source s u 181)
    (Quadratic.next s u 0 0 4 (form41 s u)) :=
  propagate spec (Minus.grade34 _ _) (starts41 spec) 0

end
end Ericksen.AppendixJ.Ends
