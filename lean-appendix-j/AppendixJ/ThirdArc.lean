import AppendixJ.ThirdCoefficient
import AppendixJ.TransRemainder
import AppendixJ.ThirdSubstitution

namespace Ericksen.AppendixJ.Third
open MvPolynomial Jet Section Pivot Normal Quadratic Transverse
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 380000
local notation "P" => Poly 17
local notation "V" => Fin 17 → ℂ
variable {s u m p a : ℂ}

variable {s u : ℝ}

/-- No division by the leading conic coefficient is required for
the table of binary cubics itself. -/
theorem factors (c : Chart s u a) : Factors (gap s u) (ratio s u) a :=
  ⟨c.m,c.p,(Pencil.coordinates c).jm,(Pencil.coordinates c).jp,c.nz,
    by rw [mul_comm]; exact c.minus,by rw [mul_comm]; exact c.plus⟩

theorem rescale (ha : a ≠ 0) (x t : ℂ) :
    Pencil.reduced a x 0 (2*a*t) = family a x t 0 := by
  funext i
  fin_cases i <;> simp [Pencil.reduced,family] <;> field_simp
  ring

theorem load₁ (d : Factors m p a) (x t : ℂ) :
    p*Pencil.rn40 m p a x 0 (2*a*t)/2 = right₁ m p a x t := by
  unfold Pencil.rn40 right₁
  simp only [div_eq_mul_inv,mul_inv_rev,inv_pow]
  linear_combination
    (x^2*(a^2*m*p^2+11*a^2*p+11*m*p+1)/4*(m+1)⁻¹) * mul_inv_cancel₀ d.hp +
    (4*p*t^2*(a^2*p+1)*(p+1)⁻¹*(a*a⁻¹+1)) * mul_inv_cancel₀ d.ha

theorem load₂ (c : Chart s u a) (x t : ℂ) :
    ratio s u*Pencil.rn44 (gap s u) (ratio s u) a x 0 (2*a*t) /
        (2*(u:ℂ)*Pivot.scale s u*gap s u*(ratio s u*a^2-1)) =
      right₂ (gap s u) (ratio s u) x := by
  have e : (u:ℂ)*Pivot.scale s u*gap s u = ratio s u+1 := by
    have v := Pencil.coordinates c
    rw [v.eh,show (u:ℂ)*((gap s u+1)/gap s u)*gap s u = (u:ℂ)*(gap s u+1) from by
      field_simp [c.m]]
    exact (eq_div_iff v.jm).mp v.eu
  rw [show 2*(u:ℂ)*Pivot.scale s u*gap s u = 2*(ratio s u+1) from by rw [← e]; ring]
  unfold Pencil.rn44 right₂
  have d := factors c
  rw [mul_comm (a^2)]
  field_simp [d.hp,d.jm,d.jp,c.minus]
  ring

theorem displacement (c : Chart s u a) (x t : ℂ) :
    insertSolved ℂ (forcingPair s u a x (2*a*t)) =
    two (fifth (gap s u) (ratio s u) a x t) (eighth (gap s u) (ratio s u) a x t) := by
  simp only [forcingPair,pairOfRows,load₁ (factors c),load₂ c]
  rw [mul_comm (ratio s u) (a^2)]
  simp [insertSolved,two,fifth,eighth,bend5,bend8,mul_assoc]

/-- Extract the two normal displacements before taking any pivot
combination, so that the same displacement works for all six rows. -/
theorem extract (c : Chart s u a) (x t : ℂ) (i : Fin 6) :
    let y := family a x t 0
    let w := two (fifth (gap s u) (ratio s u) a x t) (eighth (gap s u) (ratio s u) a x t)
    (Polar.readings c).cube x (2*a*t) i =
      reading s u a y w (cubicIndices i) -
      ∑ k, Polar.w s u a (cubicIndices i) k * reading s u a y w (selected k) := by
  rw [computed_cube c]
  simp only [correctedCube,rescale c.nz,displacement c,Polar.six,Function.comp_apply]
  exact correction a _ _ _ (by simp [family]) (by simp [two])

end
end Ericksen.AppendixJ.Third
