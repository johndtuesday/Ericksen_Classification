import Ericksen.FrameQuadraticExpansion
import Ericksen.CentralResidualValues
import Mathlib.Algebra.MvPolynomial.Funext

namespace Ericksen.Plane
noncomputable section
open Frame Local Compatibility MvPolynomial

/-- Evaluation commutes with the explicit sparse polynomial formula,
including in a square-zero extension or after complexification. -/
theorem expanded_first_evaluation {A : Type*} [CommRing A] [Algebra ℝ A] (d : V) (x : Fin 9 → A) (s : Fin 27) :
    aeval x (expandedFirst d (X : Fin 9 → Poly 9) s)=expandedFirst d x s := by
  fin_cases s <;> simp [expandedFirst]

/-- Equality of polynomials over the real coefficient ring. Every
specialization in a commutative real algebra follows from this identity. -/
theorem first_formula_polynomial (d : V) (spec : Spectrum d) (s : Fin 27) :
    firstPart d (geometricRhs d) s=expandedFirst d (X : Fin 9 → Poly 9) s := by
  apply MvPolynomial.funext
  intro x
  change aeval x _=aeval x _
  rw [fibre_first_correct,expanded_first_evaluation,real_first_expansion d spec]

/-- The kernel-checked 27 quadratic expansions apply in arbitrary real algebras. -/
theorem expanded_first_correct {A : Type*} [CommRing A] [Algebra ℝ A] (d : V) (spec : Spectrum d)
    (x : Fin 9 → A) (s : Fin 27) : fibreFirst d x s=expandedFirst d x s := by
  rw [←fibre_first_correct,first_formula_polynomial d spec,expanded_first_evaluation]

/-- The symmetric polar form is obtained by differentiating the sparse
table. This is valid for any pair of specified arguments. -/
theorem expanded_polar_correct {A : Type*} [CommRing A] [Algebra ℝ A] (d : V) (spec : Spectrum d)
    (x y : Fin 9 → A) (s : Fin 27) :
    firstPolar d x y s=(expandedFirst d (fun j => fibreJet (x j) (y j)) s).snd := by
  rw [←expanded_first_correct d spec,fibre_first_diagonal,(first_pair_jet ..).2]
  exact add_comm .. 

end
end Ericksen.Plane
