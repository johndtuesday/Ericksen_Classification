import AppendixJ.ConeFromRows

open Ericksen.AppendixJ

example : changeNine true (fun j => (2 : ℂ) * centerHead 2 3 j) =
    fun j => (-2 * 3^2) * centerHead (2/3) (1/3) j :=
  reverse_center_head 2 (by norm_num)

example : changeNine false (cylinderBrackets 2 1 0) = cylinderBrackets 2 0 (-1) := by
  funext i
  fin_cases i <;> simp [changeNine,planarNine,cylinderBrackets]

example (a : ℂ) (h : a^2 = 11) : (a⁻¹)^2 ≠ 11 := by
  rw [inv_pow,h]
  norm_num

example (x t : ℂ) (h : x^2 + 2*x*t + 3*t^2 = 0) (k : t^2*(x+4*t) = 0) :
    x = 0 ∧ t = 0 :=
  conic_cubic_isolation h k (by norm_num)

example {A : Type} [CommRing A] [Algebra ℂ A] (F : LabelFrame A) :
    (F.change true).read.range = F.read.range :=
  F.change_range true

#print axioms LabelFrame.dq_mem
#print axioms LabelFrame.change_range
#print axioms LabelFrame.choose_roots
#print axioms LabelFrame.decreasing_bound
#print axioms LabelFrame.choose_chart
#print axioms independent_outside
#print axioms ChartRows.bound
#print axioms PolynomialFamily.ordered_incidence
#print axioms PolynomialFamily.dimension_from_rows
#print axioms cone_dimension_from_rows
