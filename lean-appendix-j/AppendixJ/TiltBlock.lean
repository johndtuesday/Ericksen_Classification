import AppendixJ.PivotSolve

namespace Ericksen.AppendixJ.Pivot
open MvPolynomial Section
noncomputable section
set_option maxHeartbeats 2600000

/-- Five coefficient rows after putting z₁₃ = 0. The columns are
z₆², m z₆ W/a, m W², m W z₁₁ and m W z₁₅/a with W = z₇ + z₁₁. -/
def block {B : Type*} [CommRing B] (v A B' D E F : B) : Fin 5 → B :=
  ![-5*A+5*B'+4*D-E+F,
    -2*A-B'+(v-1)*D,
    5*A-B'-(1+v)*D+5*E+F,
    30*A-9*B'+(4-9*v)*D+38*E+13*F,
    -30*A+29*B'+(3+4*v)*D-18*E-3*F]

/-- The v-dependent column can be eliminated without dividing by
any polynomial in v. This matters at special angles. -/
theorem block_zero {B : Type*} [CommRing B] [Algebra ℂ B]
    {v A Y D E F : B} (h : ∀ i, block v A Y D E F i = 0) :
    A = 0 ∧ Y = 0 ∧ D = 0 ∧ E = 0 ∧ F = 0 := by
  have h0 : -5*A+5*Y+4*D-E+F = 0 := h 0
  have h1 : -2*A-Y+(v-1)*D = 0 := h 1
  have h2 : 5*A-Y-(1+v)*D+5*E+F = 0 := h 2
  have h3 : 30*A-9*Y+(4-9*v)*D+38*E+13*F = 0 := h 3
  have h4 : -30*A+29*Y+(3+4*v)*D-18*E-3*F = 0 := h 4
  have eight : IsUnit (8 : B) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (8 : ℂ) ≠ 0)).map
      (algebraMap ℂ B)
  have k : IsUnit (896 : B) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (896 : ℂ) ≠ 0)).map
      (algebraMap ℂ B)
  have six : IsUnit (6 : B) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (6 : ℂ) ≠ 0)).map
      (algebraMap ℂ B)
  have d : D = 0 := by
    apply eight.mul_right_eq_zero.mp
    linear_combination 5*h0+5*h2-h3-h4
  rw [d,mul_zero] at h1 h2 h3
  rw [d] at h0 h4
  have a : A = 0 := by
    apply k.mul_right_eq_zero.mp
    linear_combination -247*h0-368*h1-311*h2+51*h3+35*h4
  have y : Y = 0 := by linear_combination -h1-2*a
  have e : E = 0 := by
    apply six.mul_right_eq_zero.mp
    linear_combination h2-h0-10*a+6*y
  exact ⟨a,y,d,e,by linear_combination h0+5*a-5*y+e⟩

theorem block_map {B R : Type*} [CommRing B] [CommRing R] (q : B →+* R)
    (v A Y D E F : B) (i : Fin 5) :
    q (block v A Y D E F i) = block (q v) (q A) (q Y) (q D) (q E) (q F) i := by
  fin_cases i <;> simp [block,map_ofNat]

end
end Ericksen.AppendixJ.Pivot
