import Mathlib.Tactic.Ring
import Mathlib.Algebra.Field.Basic

namespace Ericksen.Plane
section
variable {K : Type*} [Field K]

/-- Ascending coefficient order for a univariate polynomial. -/
def scalarHorner (z : K) : List K → K
  | [] => 0
  | c::cs => c+z*scalarHorner z cs

/-- Homogenization at a single denominator. Every term has a
nonnegative exponent, including when the list contains trailing zeros. -/
def clearedHorner (z : K) : List K → K
  | [] => 0
  | c::cs => c*z^cs.length+clearedHorner z cs

/-- Clearing a unit denominator is exact even when the coefficients
depend on the denominator. -/
theorem scalar_horner_clear (z : K) (unit : z≠0) (cs : List K) :
    z^cs.length*scalarHorner z⁻¹ cs=z*clearedHorner z cs := by
  induction cs with
  | nil => simp [scalarHorner,clearedHorner]
  | cons c cs ih =>
    simp only [List.length_cons,pow_succ,scalarHorner,clearedHorner]
    calc
      _ = c*z^cs.length*z + (z*z⁻¹)*(z^cs.length*scalarHorner z⁻¹ cs) := by ring
      _ = _ := by rw [mul_inv_cancel₀ unit,one_mul,ih]; ring

/-- A denominator-free zero certificate proves the original equality
at every specialization where the denominator is a unit. -/
theorem scalar_horner_zero {z : K} (unit : z≠0) (cs : List K) (h : clearedHorner z cs=0) :
    scalarHorner z⁻¹ cs=0 := by
  exact (mul_eq_zero.mp ((scalar_horner_clear z unit cs).trans (by rw [h,mul_zero]))).resolve_left (pow_ne_zero _ unit)

end
end Ericksen.Plane
