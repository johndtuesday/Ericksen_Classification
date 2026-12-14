import AppendixJ.SectionTests

namespace Ericksen.AppendixJ.Pivot
open MvPolynomial Section
noncomputable section
set_option maxHeartbeats 2000000

/-- m is the ratio of the two gaps and p is its product with s. -/
def gap (s u : ℂ) := (u-1)/(s-u)
def scale (s u : ℂ) := (s-1)/(u-1)
def ratio (s u : ℂ) := s*gap s u

variable {s u a : ℂ}

/-- The seven linear rows need only the two signed divisors. -/
structure Chart (s u a : ℂ) : Prop where
  spec : Angle.Simple s u
  nz : a ≠ 0
  plus : ratio s u*a^2+1 ≠ 0
  minus : ratio s u*a^2-1 ≠ 0

theorem chart_of_regular (h : Angle.Simple s u) (reg : Angle.regular s u (a^2)) :
    Chart s u a := by
  obtain ⟨an,gp,gm,_⟩ := Angle.regular_iff.mp reg
  have ne := sub_ne_zero.mpr h.su
  refine ⟨h,fun z => an (by simp [z]),?_,?_⟩
  · have k : (s-u)*(ratio s u*a^2+1) = (Angle.gp s u).eval (a^2) := by
      simp only [ratio,gap,Angle.gp,Angle.eval_step,Polynomial.eval_C]
      field_simp [ne]
    exact right_ne_zero_of_mul (k.symm ▸ gp : (s-u)*(ratio s u*a^2+1) ≠ 0)
  · have k : (s-u)*(ratio s u*a^2-1) = (Angle.gm s u).eval (a^2) := by
      simp only [ratio,gap,Angle.gm,Angle.eval_step,Polynomial.eval_C]
      field_simp [ne]; ring
    exact right_ne_zero_of_mul (k.symm ▸ gm : (s-u)*(ratio s u*a^2-1) ≠ 0)

theorem Chart.m (c : Chart s u a) : gap s u ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr c.spec.u1) (sub_ne_zero.mpr c.spec.su)
theorem Chart.h (c : Chart s u a) : scale s u ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr c.spec.s1) (sub_ne_zero.mpr c.spec.u1)
theorem Chart.p (c : Chart s u a) : ratio s u ≠ 0 :=
  mul_ne_zero c.spec.s0 c.m

variable {B : Type*} [CommRing B]

/-- The block containing z₁₀, z₁₂, z₁₄, z₁₆ after using the first equation.
A is the error in z₁₀, D is the rescaled z₁₆. -/
theorem first_block {b p A Y Z D : B} (two : IsUnit (2 : B))
    (bn : IsUnit b) (mn : IsUnit (p*b^2-1))
    (e7 : 2*A-4*b*Y+2*Z-D = 0) (e18 : A-Z = 0)
    (e52 : 3*p*b*D-p*b*(3*p*b^2+7)*Z+(11*p*b^2+1)*Y-2*p*b*A = 0)
    (e79 : 3*b*D+2*b*(2*p*b^2-3)*Z+12*b^2*Y-10*b*A = 0) :
    A = 0 ∧ Y = 0 ∧ Z = 0 ∧ D = 0 := by
  have z := sub_eq_zero.mp e18
  subst Z
  have a0 : A = 0 := by
    apply two.mul_right_eq_zero.mp
    apply (two.mul_right_eq_zero).mp
    apply bn.mul_right_eq_zero.mp
    apply mn.mul_right_eq_zero.mp
    linear_combination e79 + 3*b*e7
  have y0 : Y = 0 := by
    apply mn.mul_right_eq_zero.mp
    linear_combination -e52 - 3*p*b*e7 - 3*p*b*(p*b^2-1)*a0
  exact ⟨a0,y0,a0,by linear_combination -e7+4*a0-4*b*y0⟩

/-- Rows 40 and 44 split into a sum and a difference. -/
theorem second_block {b p H U V W : B} (two : IsUnit (2 : B)) (bn : IsUnit b)
    (pn : IsUnit p) (plus : IsUnit (p*b^2+1))
    (e40 : p*b*(p*b^2+3)*V-(3*p*b^2+1)*U-p*b*H*W = 0)
    (e44 : p*b*H*W+p*b*(p*b^2-1)*V+(p*b^2-1)*U = 0) :
    U = b*p*V ∧ 2*(p*b^2-1)*V = -H*W := by
  have r : U = b*p*V := by
    apply sub_eq_zero.mp
    apply two.mul_right_eq_zero.mp
    apply plus.mul_right_eq_zero.mp
    linear_combination -e40-e44
  refine ⟨r,?_⟩
  apply sub_eq_zero.mp
  apply bn.mul_right_eq_zero.mp
  apply pn.mul_right_eq_zero.mp
  linear_combination e44-(p*b^2-1)*r

end
end Ericksen.AppendixJ.Pivot
