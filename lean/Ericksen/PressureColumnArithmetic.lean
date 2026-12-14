import Ericksen.PressurePolynomialColumns

namespace Ericksen.Plane.Dilation
noncomputable section
open Polynomial PressureExpr
open scoped Polynomial

/-- The z coefficient of a sum of pressure expressions. -/
theorem pressure_column_sum (f g : PressureExpr ℝ) (j : ℕ) :
    pressureColumn (f+g) j=pressureColumn f j+pressureColumn g j:=by
  exact coeff_add ..

/-- The z coefficient of a difference of pressure expressions. -/
theorem pressure_column_difference (f g : PressureExpr ℝ) (j : ℕ) :
    pressureColumn (f-g) j=pressureColumn f j-pressureColumn g j:=by
  change (polynomial f + -polynomial g).coeff j=_;rw [coeff_add,coeff_neg];exact (sub_eq_add_neg ..).symm

/-- The z coefficient of a negative of pressure expressions. -/
theorem pressure_column_negative (f : PressureExpr ℝ) (j : ℕ) :
    pressureColumn (-f) j=-pressureColumn f j:=by
  exact coeff_neg ..

private theorem prod0 (f g : PressureExpr ℝ) : pressureColumn (f*g) 0=
    pressureColumn f 0*pressureColumn g 0:=by
  rw [pressure_column_product];norm_num [Finset.sum_range_succ]

private theorem prod1 (f g : PressureExpr ℝ) : pressureColumn (f*g) 1=
    pressureColumn f 0*pressureColumn g 1 + pressureColumn f 1*pressureColumn g 0:=by
  rw [pressure_column_product];norm_num [Finset.sum_range_succ]

private theorem prod2 (f g : PressureExpr ℝ) : pressureColumn (f*g) 2=
    pressureColumn f 0*pressureColumn g 2 + pressureColumn f 1*pressureColumn g 1 + pressureColumn f 2*pressureColumn g 0:=by
  rw [pressure_column_product];norm_num [Finset.sum_range_succ]

private theorem prod3 (f g : PressureExpr ℝ) : pressureColumn (f*g) 3=
    pressureColumn f 0*pressureColumn g 3 + pressureColumn f 1*pressureColumn g 2 + pressureColumn f 2*pressureColumn g 1 + pressureColumn f 3*pressureColumn g 0:=by
  rw [pressure_column_product];norm_num [Finset.sum_range_succ]

private theorem prod4 (f g : PressureExpr ℝ) : pressureColumn (f*g) 4=
    pressureColumn f 0*pressureColumn g 4 + pressureColumn f 1*pressureColumn g 3 + pressureColumn f 2*pressureColumn g 2 + pressureColumn f 3*pressureColumn g 1 + pressureColumn f 4*pressureColumn g 0:=by
  rw [pressure_column_product];norm_num [Finset.sum_range_succ]

private theorem prod5 (f g : PressureExpr ℝ) : pressureColumn (f*g) 5=
    pressureColumn f 0*pressureColumn g 5 + pressureColumn f 1*pressureColumn g 4 + pressureColumn f 2*pressureColumn g 3 + pressureColumn f 3*pressureColumn g 2 + pressureColumn f 4*pressureColumn g 1 + pressureColumn f 5*pressureColumn g 0:=by
  rw [pressure_column_product];norm_num [Finset.sum_range_succ]

/-- Coefficients of the radial and reciprocal indeterminates and real constants. -/
theorem pressure_column_atoms (v : ℝ) (j : ℕ) :
    pressureColumn .radial j=(if j=0 then Polynomial.X else 0) ∧
    pressureColumn .reciprocal j=(if j=1 then 1 else 0) ∧
    pressureColumn (.const v) j=(if j=0 then Polynomial.C v else 0) := by
  simp [pressureColumn,polynomial,PressureExpr.read,coeff_C,coeff_X,eq_comm]

private theorem lit0 (j : ℕ) : pressureColumn 0 j=(if j=0 then 0 else 0):=by
  simpa using (pressure_column_atoms 0 j).2.2
private theorem lit1 (j : ℕ) : pressureColumn 1 j=(if j=0 then 1 else 0):=by
  simpa using (pressure_column_atoms 1 j).2.2
private theorem lit2 (j : ℕ) : pressureColumn 2 j=(if j=0 then 2 else 0):=by
  simpa using (pressure_column_atoms 2 j).2.2
private theorem lit3 (j : ℕ) : pressureColumn 3 j=(if j=0 then 3 else 0):=by
  simpa using (pressure_column_atoms 3 j).2.2
private theorem lit4 (j : ℕ) : pressureColumn 4 j=(if j=0 then 4 else 0):=by
  simpa using (pressure_column_atoms 4 j).2.2
private theorem lit5 (j : ℕ) : pressureColumn 5 j=(if j=0 then 5 else 0):=by
  simpa using (pressure_column_atoms 5 j).2.2
private theorem lit6 (j : ℕ) : pressureColumn 6 j=(if j=0 then 6 else 0):=by
  simpa using (pressure_column_atoms 6 j).2.2
private theorem lit8 (j : ℕ) : pressureColumn 8 j=(if j=0 then 8 else 0):=by
  simpa using (pressure_column_atoms 8 j).2.2
private theorem lit12 (j : ℕ) : pressureColumn 12 j=(if j=0 then 12 else 0):=by
  simpa using (pressure_column_atoms 12 j).2.2
private theorem lit16 (j : ℕ) : pressureColumn 16 j=(if j=0 then 16 else 0):=by
  simpa using (pressure_column_atoms 16 j).2.2
private theorem lit20 (j : ℕ) : pressureColumn 20 j=(if j=0 then 20 else 0):=by
  simpa using (pressure_column_atoms 20 j).2.2
private theorem lit64 (j : ℕ) : pressureColumn 64 j=(if j=0 then 64 else 0):=by
  simpa using (pressure_column_atoms 64 j).2.2
private theorem lit96 (j : ℕ) : pressureColumn 96 j=(if j=0 then 96 else 0):=by
  simpa using (pressure_column_atoms 96 j).2.2

register_simp_attr pressure_columns

/-- Expand the finite convolution and formal derivatives for the low-order columns. -/
macro "expand_pressure_columns" : tactic => 
  `(tactic| simp (config := {decide := true}) only [pressure_columns,pressure_column_radial,pressure_column_reciprocal,pressure_column_sum,pressure_column_difference,
    pressure_column_negative,prod0,prod1,prod2,prod3,prod4,prod5,lit0,lit1,lit2,lit3,lit4,lit5,lit6,lit8,lit12,lit16,lit20,lit64,lit96,
    (pressure_column_atoms 0 _).1,(pressure_column_atoms 0 _).2.1,(pressure_column_atoms _ _).2.2,
    Nat.reduceAdd, Nat.cast_ofNat,if_true,if_false,one_mul,mul_one,zero_mul,mul_zero,
    add_zero,zero_add,sub_zero,zero_sub,neg_zero,derivative_zero,derivative_one,derivative_C,derivative_X,
    derivative_X_pow,derivative_ofNat,derivative_pow, Nat.reduceSub,derivative_add,derivative_sub,derivative_neg,derivative_mul,map_ofNat,map_zero,map_one])
end
end Ericksen.Plane.Dilation
