import AppendixJ.RayEquations

namespace Ericksen.AppendixJ
variable {x y m l k A B C : ℂ}

/-- Plane of zero rates spanned by the first two principal axes,
with vanishing bracket on that plane. Columns 12 and 20 lie in it. -/
def planeRay (x y m l : ℂ) : ConstantBracket := ⟨x,y,0,0,0,0,0,l,m⟩

/-- Comparing the two sectional blocks after clearing AB isolates
both twist squares. No nonisotropic eigenvector is assumed. -/
theorem plane_ray_twists (spec : SimpleRuler A B C)
    (g : RayFlat (planeRay x y m l) 0 0 k 1 1 1)
    (d : RayFlat (planeRay x y m l) 0 0 k A B C) : x = 0 ∧ y = 0 := by
  have a := g.n0
  have b := g.n1
  have c := d.n0
  have e := d.n1
  simp only [raySection,fixedSection,turnBracket,planeRay] at a b c e
  constructor
  · apply pow_eq_zero (n := 2)
    apply (mul_eq_zero.mp (show A*(A-B)*x^2 = 0 by
      linear_combination (3*A*B*a + A*B*b - 3*c - e)/8)).resolve_left
    exact mul_ne_zero spec.a (sub_ne_zero.mpr spec.ab)
  · apply pow_eq_zero (n := 2)
    apply (mul_eq_zero.mp (show B*(B-A)*y^2 = 0 by
      linear_combination (A*B*a + 3*A*B*b - c - 3*e)/8)).resolve_left
    exact mul_ne_zero spec.b (sub_ne_zero.mpr spec.ab.symm)

/-- The remaining entries give disjoint principal eigenspaces.
The zero option will disappear after reading the selected slots. -/
theorem plane_ray_shape (spec : SimpleRuler A B C)
    (g : RayFlat (planeRay x y m l) 0 0 k 1 1 1)
    (d : RayFlat (planeRay x y m l) 0 0 k A B C) :
    RayShape (planeRay x y m l) 0 0 k := by
  obtain ⟨rfl,rfl⟩ := plane_ray_twists spec g d
  have a := g.n0
  have b := g.n1
  have c := g.n2
  simp only [raySection,fixedSection,turnBracket,planeRay] at a b c
  have am : m*(m+k) = 0 := by linear_combination -a/4
  have bl : l*(l-k) = 0 := by linear_combination -b/4
  have lc : l*m = 0 := by linear_combination c/4
  rcases mul_eq_zero.mp lc with rfl|rfl
  · rcases mul_eq_zero.mp am with rfl|mh
    · exact .inl rfl
    · rw [eq_neg_of_add_eq_zero_left mh]
      exact .inr (.inl ⟨rfl,rfl⟩)
  · rcases mul_eq_zero.mp bl with rfl|lh
    · exact .inl rfl
    · rw [sub_eq_zero.mp lh]
      exact .inr (.inr (.inl ⟨rfl,by simp [planeRay]⟩))

end Ericksen.AppendixJ
