import AppendixJ.PivotGraph

namespace Ericksen.AppendixJ.Plus
open MvPolynomial Section Pivot
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 200000
variable {B : Type*} [CommRing B]

/-- Row 55 supplies the one relation missing from the usual seven pivots. -/
theorem solve_repaired {a m h p u v w : B} {z : Fin 17 → B}
    (two : IsUnit (2 : B)) (an : IsUnit a) (mn : IsUnit m) (hn : IsUnit h)
    (pn : IsUnit p) (un : IsUnit u) (z5 : z 5 = a*p*z 8)
    (minus : IsUnit (p*a^2-1)) (vi : a^2*v = 1) (wi : 2*(p*a^2-1)*w = 1)
    (cut0 : z 0 = 0) (cut1 : z 1 = 0) (cut4 : z 4 = 0)
    (rows : ∀ i, profile a m h p u z i = 0) :
    z = linear a m h p v w (z ∘ collisionSlots.free) := by
  have four : IsUnit (4 : B) := by convert two.mul two using 1; norm_num
  have f : first a m z = 0 := (four.neg.mul_right_eq_zero).mp (rows 0)
  have b := rows 1
  have c := rows 2
  have g := rows 6
  simp only [profile,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
    f,mul_zero,zero_add,sub_zero] at b c g
  obtain ⟨da,z12,z14,d⟩ := first_block two an minus
    ((two.mul an).mul_right_eq_zero.mp b) (mn.mul_right_eq_zero.mp (four.mul_right_eq_zero.mp c))
    (two.mul_right_eq_zero.mp (rows 5)) (two.neg.mul_right_eq_zero.mp g)
  have z10 : z 10 = 3*a*z 11+z 15 := by unfold delta at da; linear_combination da
  have z16 := hn.mul_right_eq_zero.mp d
  have e44 := (((two.neg.mul un).mul hn).mul mn).mul_right_eq_zero.mp
    (show -2*u*h*m*(p*a*h*z 13+p*a*(p*a^2-1)*z 8+(p*a^2-1)*z 5) = 0 from rows 4)
  have r : 2*(p*a^2-1)*z 8 = -h*z 13 := by
    apply sub_eq_zero.mp
    apply an.mul_right_eq_zero.mp
    apply pn.mul_right_eq_zero.mp
    linear_combination e44-(p*a^2-1)*z5
  have z8 : z 8 = -(w*h*z 13) := by linear_combination w*r-z 8*wi
  have z3 : z 3 = -(v*(a*z 6+a*(3*a*z 11+z 15)+m*(z 7+z 11))) := by
    unfold first at f
    rw [z10] at f
    linear_combination v*f-z 3*vi
  funext i
  fin_cases i <;> simp [linear,collisionSlots,cut0,cut1,cut4,z3,z5,z8,z10,z12,z14,z16]

end
end Ericksen.AppendixJ.Plus
