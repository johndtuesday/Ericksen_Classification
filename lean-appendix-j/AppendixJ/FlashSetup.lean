import AppendixJ.FlashFlow

namespace Ericksen.AppendixJ.Collision
open MvPolynomial Jet Section Radix
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 280000

/-- Both choices of the square root, with no positivity assumption
on a complex coordinate. -/
structure Place (s u : ℝ) (a : ℂ) : Prop extends Regular a where
  first : (s:ℂ) = 1/a^4
  last : (u:ℂ) = -1/a^2
  diff : 1-a^4 ≠ 0
  plus : a^2+1 ≠ 0

variable {s u : ℝ} {a : ℂ}

theorem position (spec : Angle.Simple s u) (hu : 0 < u)
    (eq : s = u^2) (ua : (u:ℂ)*a^2 = -1) : Place s u a := by
  have n := Axial.parameter ua
  have l : (u:ℂ) = -1/a^2 := (eq_div_iff (pow_ne_zero _ n)).mpr ua
  have f : (s:ℂ) = 1/a^4 := by rw [eq,Complex.ofReal_pow,l]; field_simp; ring
  have d : 1-a^4 ≠ 0 := by
    intro e
    exact spec.s1 (f.trans ((div_eq_one_iff_eq (pow_ne_zero 4 n)).mpr (sub_eq_zero.mp e)))
  refine ⟨⟨n,Axial.gap hu ua⟩,f,l,d,?_⟩
  intro e
  apply d
  linear_combination (1-a^2)*e

variable (b : Place s u a)
include b
theorem Place.ratio : labelRatio (ascending s u) = -(a^2-1)/a^2 := by
  change ((s:ℂ)-1)/(1-(u:ℂ)) = _
  rw [b.first,b.last]
  have n := b.nz
  have p := b.plus
  rw [show 1- -1/a^2 = (a^2+1)/a^2 by field_simp]
  field_simp
  ring

theorem Place.left : (s:ℂ)-1 = (1-a^4)/a^4 := by
  rw [b.first]; have n := b.nz; field_simp
theorem Place.right : 1-(u:ℂ) = (a^2+1)/a^2 := by
  rw [b.last]; have n := b.nz; field_simp
theorem Place.wide : (s:ℂ)-(u:ℂ) = (a^2+1)/a^4 := by
  rw [b.first,b.last]; have n := b.nz; field_simp; ring
theorem Place.shift : labelRatio (ascending s u)+1 = 1/a^2 := by
  rw [b.ratio]; have n := b.nz; field_simp
theorem Place.complement : -labelRatio (ascending s u)-1 = -1/a^2 := by
  rw [b.ratio]; have n := b.nz; field_simp

end
end Ericksen.AppendixJ.Collision
