import Ericksen.PressureResiduals

namespace Ericksen.Plane.Dilation
noncomputable section
open Polynomial PressureExpr
open scoped Polynomial

/-- Polynomial in u multiplying z^j in a cleared pressure expression. -/
def pressureColumn (e : PressureExpr ℝ) (j : ℕ) := (polynomial e).coeff j

/-- The product column is the finite coefficient convolution. -/
theorem pressure_column_product (e f : PressureExpr ℝ) (j : ℕ) :
    pressureColumn (e*f) j=∑ k ∈ Finset.range (j+1),pressureColumn e k*pressureColumn f (j-k) := by
  change (polynomial e*polynomial f).coeff j=_
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk];rfl

/-- Taking the radial derivative differentiates each coefficient polynomial. -/
theorem pressure_column_radial (e : PressureExpr ℝ) (j : ℕ) :
    pressureColumn (formalD true e) j=(pressureColumn e j).derivative := by
  induction e generalizing j with
  | const a=>simp [formalD,pressureColumn,polynomial,PressureExpr.read,coeff_C];split_ifs <;> simp
  | radial=>simp [formalD,pressureColumn,polynomial,PressureExpr.read,coeff_C];split_ifs <;> simp_all [coeff_one]
  | reciprocal=>simp [formalD,pressureColumn,polynomial,PressureExpr.read,coeff_X];split_ifs <;> simp
  | plus f g a b=>
    change (polynomial (formalD true f)+polynomial (formalD true g)).coeff j=derivative ((polynomial f+polynomial g).coeff j)
    simp only [coeff_add,derivative_add];exact congrArg₂ (·+·) (a j) (b j)
  | minus f a=>
    change (-polynomial (formalD true f)).coeff j=derivative ((-polynomial f).coeff j)
    simp only [coeff_neg,derivative_neg];exact congrArg Neg.neg (a j)
  | times f g a b=>
    change (polynomial (formalD true f*g)+polynomial (f*formalD true g)).coeff j=_
    rw [coeff_add]
    change pressureColumn (formalD true f*g) j+pressureColumn (f*formalD true g) j=derivative (pressureColumn (f*g) j)
    simp only [pressure_column_product,a,b,map_sum,derivative_mul,Finset.sum_add_distrib]

/-- The reciprocal derivative shifts the column and multiplies by j+1. -/
theorem pressure_column_reciprocal (e : PressureExpr ℝ) (j : ℕ) :
    pressureColumn (formalD false e) j=pressureColumn e (j+1)*(j+1 : ℕ) := by
  have h : polynomial (formalD false e)=derivative (polynomial e) := by
    induction e with
    | const a=>simp [formalD,polynomial,PressureExpr.read]
    | radial=>simp [formalD,polynomial,PressureExpr.read]
    | reciprocal=>simp [formalD,polynomial,PressureExpr.read]
    | plus f g a b=>simpa [polynomial,formalD,PressureExpr.read] using congrArg₂ (·+·) a b
    | times f g a b=>
      change polynomial (formalD false f)*polynomial g+polynomial f*polynomial (formalD false g)=derivative (polynomial f*polynomial g)
      rw [a,b,derivative_mul]
    | minus f a=>simpa [polynomial,formalD,PressureExpr.read] using congrArg Neg.neg a
  change (polynomial _).coeff j=_
  rw [h,coeff_derivative];simp [pressureColumn,Nat.cast_succ]

/-- Coefficients of a cleared numerator vanish at every order once the
open-image continuation has identified the zero polynomial. -/
theorem pressure_column_zero {e : PressureExpr ℝ} (h : polynomial e=0) (j : ℕ) : pressureColumn e j=0 := by simp [pressureColumn,h]

end
end Ericksen.Plane.Dilation
