import AppendixJ.PivotProfiles

namespace Ericksen.AppendixJ.Pivot
open MvPolynomial Section
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 200000
variable {B : Type*} [CommRing B]

/-- y has the free order 2, 6, 7, 9, 11, 13, 15. The two inverse
parameters are 1/a² and 1/(2(pa²-1)). -/
def linear (a m h p v w : B) (y : Fin 7 → B) : Fin 17 → B :=
  let q := 3*a*y 4+y 6
  let r := -(w*h*y 5)
  ![0,0,y 0,-(v*(a*y 1+a*q+m*(y 2+y 4))),0,a*p*r,y 1,y 2,r,y 3,q,y 4,0,y 5,0,y 6,0]

theorem solve {a m h p u v w : B} {z : Fin 17 → B}
    (two : IsUnit (2 : B)) (an : IsUnit a) (mn : IsUnit m) (hn : IsUnit h)
    (pn : IsUnit p) (un : IsUnit u) (plus : IsUnit (p*a^2+1))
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
  obtain ⟨z5,r⟩ := second_block two an pn plus
    (two.mul_right_eq_zero.mp (rows 3)) ((((two.neg.mul un).mul hn).mul mn).mul_right_eq_zero.mp (rows 4))
  have z8 : z 8 = -(w*h*z 13) := by linear_combination w*r-z 8*wi
  have z3 : z 3 = -(v*(a*z 6+a*(3*a*z 11+z 15)+m*(z 7+z 11))) := by
    unfold first at f
    rw [z10] at f
    linear_combination v*f-z 3*vi
  funext i
  fin_cases i <;> simp [linear,collisionSlots,cut0,cut1,cut4,z3,z5,z8,z10,z12,z14,z16]

def tangent (s u a : ℂ) : Fin 17 → Poly 7 :=
  linear (C a) (C (gap s u)) (C (scale s u)) (C (ratio s u)) (C ((a^2)⁻¹))
    (C ((2*(ratio s u*a^2-1))⁻¹)) X

theorem free_tangent (s u a : ℂ) (i : Fin 7) :
    tangent s u a (collisionSlots.free i) = X i := by
  fin_cases i <;> rfl

theorem tangent_map {d : ℕ} (s u a : ℂ) (L : Poly 7 →ₐ[ℂ] Poly d) :
    L ∘ tangent s u a =
      linear (C a) (C (gap s u)) (C (scale s u)) (C (ratio s u)) (C ((a^2)⁻¹))
        (C ((2*(ratio s u*a^2-1))⁻¹)) (L ∘ X) := by
  have h (x : ℂ) : L (C x) = C x := L.commutes x
  funext i
  fin_cases i <;> simp [tangent,linear,h,map_ofNat]

end
end Ericksen.AppendixJ.Pivot
