import AppendixJ.MinusLinear
import AppendixJ.SectionRows

namespace Ericksen.AppendixJ.Minus
open MvPolynomial
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {B : Type} [CommRing B]

/-- Both choices of free readings in one formula. At the progression
x 4 and x 5 are z₁₁ and z₁₄. -/
def graph (on : Bool) (a m p : B) (x : Fin 7 → B) : Fin 17 → B :=
  let z11 := if on then x 4 else x 1
  let z10 := 3*a*z11+x 5+x 6
  ![0,0,if on then -x 6 else x 4,
    -(p*(a*x 2+a*z10+m*(x 3+z11+a*x 1))),x 1,p*a*x 2,x 2,x 3,x 2,x 0,z10,
    z11,p*a*x 5,0,x 5,x 6,0]

theorem solve {a m h p : B} {z : Fin 17 → B}
    (two : IsUnit (2 : B)) (an : IsUnit a) (mn : IsUnit m) (hn : IsUnit h)
    (pn : IsUnit (p+1)) (e : p*a^2 = 1)
    (rows : ∀ i, pivot i → slope a m h p (a^2) z i = 0) :
    z 13 = 0 ∧ z 16 = 0 ∧ z 10 = 3*a*z 11 + z 14 + z 15 ∧ z 5 = p*a*z 8 ∧
    z 12 = p*a*z 14 ∧
    z 3 = -(p*(a*z 6 + a*(3*a*z 11 + z 14 + z 15) + m*(z 7 + z 11 + a*z 4))) := by
  have four : IsUnit (4 : B) := by convert two.mul two using 1; norm_num
  have f := four.neg.mul_right_eq_zero.mp
    (show -4*(a^2*z 3 + a*z 6 + a*z 10 + m*(z 7 + z 11 + a*z 4)) = 0
     from rows 0 (by simp [pivot]))
  have b := rows 7 (by simp [pivot])
  have c := rows 18 (by simp [pivot])
  have d := rows 40 (by simp [pivot])
  have g := rows 44 (by simp [pivot])
  have k := rows 192 (by simp [pivot])
  simp only [slope,Nat.reduceMod,e,sub_self,zero_mul,add_zero,
    f,mul_zero,sub_zero,zero_add] at b c d g k
  have z13 := (an.mul hn).mul_right_eq_zero.mp ((two.neg.mul pn).mul_right_eq_zero.mp g)
  have z16 := (an.mul hn).mul_right_eq_zero.mp ((two.neg.mul pn).mul_right_eq_zero.mp k)
  have t := mn.mul_right_eq_zero.mp (four.mul_right_eq_zero.mp c)
  have z10 : z 10 = 3*a*z 11 + z 14 + z 15 := by linear_combination t
  refine ⟨z13,z16,z10,?_,?_,?_⟩
  · apply sub_eq_zero.mp
    apply (four.mul (an.pow 2)).mul_right_eq_zero.mp
    linear_combination -(two.mul_right_eq_zero.mp d) - a*h*z13 - 4*a*z 8*e
  · apply sub_eq_zero.mp
    apply (four.mul an).mul_right_eq_zero.mp
    linear_combination -((two.mul an).mul_right_eq_zero.mp b) + 2*t - h*z16 - 4*z 14*e
  · rw [z10] at f
    linear_combination p*f-z 3*e

theorem after_cuts (on : Bool) {a m h p : B} {z : Fin 17 → B}
    (two : IsUnit (2 : B)) (an : IsUnit a) (mn : IsUnit m) (hn : IsUnit h)
    (pn : IsUnit (p+1)) (e : p*a^2 = 1)
    (rows : ∀ i, pivot i → slope a m h p (a^2) z i = 0)
    (h0 : z 0 = 0) (h1 : z 1 = 0)
    (left : measurement (layout on).slots.first z = 0)
    (right : measurement (layout on).slots.second z = 0) :
    z = graph on a m p (z ∘ (layout on).slots.free) := by
  obtain ⟨z13,z16,z10,z5,z12,z3⟩ := solve two an mn hn pn e rows
  cases on
  · simp [measurement,layout,minusSection,coordinateSection,sub_eq_zero] at left right
    funext i
    fin_cases i <;> simp [graph,layout,minusSection,coordinateSection,h0,h1,z3,z5,z10,
      z12,z13,z16,left,right]
  · simp [measurement,layout,minusCollisionSection,coordinateSection,sub_eq_zero] at left right
    replace right := eq_neg_of_add_eq_zero_left right
    funext i
    fin_cases i <;> simp [graph,layout,minusCollisionSection,coordinateSection,h0,h1,z3,z5,z10,
      z12,z13,z16,left,right]

end
end Ericksen.AppendixJ.Minus
