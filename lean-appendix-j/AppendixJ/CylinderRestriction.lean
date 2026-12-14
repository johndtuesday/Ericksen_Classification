import AppendixJ.CylinderParameters
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Ideal.Quotient.Operations

namespace Ericksen.AppendixJ
open MvPolynomial

/-- Restrict a polynomial in the seventeen readings to one axial family.
The two target variables are its active bracket readings. -/
noncomputable def cylinderRestriction (m : Fin 3) :
    MvPolynomial (Fin 17) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  aeval (cylinderState m (X 0) (X 1))

/-- The restriction has a section obtained by reading the two active brackets. -/
theorem cylinder_restriction_surjective (m : Fin 3) : Function.Surjective (cylinderRestriction m) := by
  let g : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 17) ℂ :=
    aeval ![X (![7,3,0] m),X (![8,5,1] m)]
  have eq : (cylinderRestriction m).comp g = AlgHom.id ℂ _ := by
    ext1 i
    fin_cases i
    · simpa [g,cylinderRestriction] using (cylinder_parameters m (X (R := ℂ) (0 : Fin 2)) (X 1)).1
    · simpa [g,cylinderRestriction] using (cylinder_parameters m (X (R := ℂ) (0 : Fin 2)) (X 1)).2
  intro p
  exact ⟨g p,DFunLike.congr_fun eq p⟩

/-- Evaluation after restricting is evaluation at the actual cylinder state. -/
theorem eval_cylinder_restriction (m : Fin 3) (v : Fin 2 → ℂ) (p : MvPolynomial (Fin 17) ℂ) :
    eval v (cylinderRestriction m p) = eval (cylinderState m (v 0) (v 1)) p := by
  change eval v (eval₂ C _ p) = _
  rw [eval_eval₂]
  have vals : (fun i => eval v (cylinderState m (X (0 : Fin 2)) (X 1) i)) =
      cylinderState m (v 0) (v 1) := by
    funext i
    simpa using cylinderState_map (eval v) m (X (0 : Fin 2)) (X 1) i
  have constants : (eval v).comp (C : ℂ →+* MvPolynomial (Fin 2) ℂ) = RingHom.id ℂ := by
    ext z
    simp
  rw [vals,constants,eval₂_id]

/-- The kernel consists exactly of the polynomials vanishing on the full
complex family, even at either end of the mixing chart. -/
theorem cylinder_kernel_iff (m : Fin 3) (p : MvPolynomial (Fin 17) ℂ) :
    p ∈ RingHom.ker (cylinderRestriction m) ↔ ∀ a b : ℂ, eval (cylinderState m a b) p = 0 := by
  change cylinderRestriction m p = 0 ↔ _
  constructor
  · intro h a b
    have val := eval_cylinder_restriction m ![a,b] p
    simpa [h] using val.symm
  · intro h
    apply MvPolynomial.funext
    intro v
    simp [eval_cylinder_restriction,h]

/-- The coordinate ring of a labeled cylinder cone is the polynomial
algebra on its two independent brackets. -/
noncomputable def cylinderCoordinateEquiv (m : Fin 3) :
    (MvPolynomial (Fin 17) ℂ ⧸ RingHom.ker (cylinderRestriction m)) ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  Ideal.quotientKerAlgEquivOfSurjective (cylinder_restriction_surjective m)

end Ericksen.AppendixJ
