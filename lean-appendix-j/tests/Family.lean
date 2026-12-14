import AppendixJ.RayRing

open Ericksen.AppendixJ MvPolynomial

-- A quadratic section count cannot satisfy the flag inequality.
example : ¬ GridBound (fun n _ => ((n:ℤ)+1)^2) := by
  intro b
  apply b.no_quadratic
  intro x y
  nlinarith [Int.natCast_nonneg x]

-- Equalities are possible for linear growth on the whole quadrant.
example : GridBound (fun i j => (i:ℤ)+2*j+1) := by
  intro i j
  push_cast
  linarith

-- Check a reading of each weight in the orbit parameter.
example (x : Fin 17 → ℂ) :
    orbitPolynomial x (X 6) = Polynomial.X * Polynomial.C (x 6) := by
  rw [orbitPolynomial_X,show cylinderWeight 6 = 1 by decide,pow_one]

example (x : Fin 17 → ℂ) :
    orbitPolynomial x (X 9) = Polynomial.X^2 * Polynomial.C (x 9) :=
  orbitPolynomial_X x 9

example (x : Fin 17 → ℂ) :
    orbitPolynomial x (X 16) = Polynomial.X^3 * Polynomial.C (x 16) :=
  orbitPolynomial_X x 16

#print axioms GridBound.no_quadratic
#print axioms flag_grid
#print axioms SliceFrames.moving_curve
#print axioms SliceFrames.higher_laws
#print axioms GradedCone.family_geometry
#print axioms PolynomialFamily.alternatives
#print axioms PolynomialFamily.unique_projective
#print axioms PolynomialFamily.minimal_dimension
#print axioms PolynomialFamily.cylinder_incidence
#print axioms PolynomialFamily.dimension_from_charts
