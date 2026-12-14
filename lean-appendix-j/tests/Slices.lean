import AppendixJ.SliceGeometry
import AppendixJ.NormalizedField

open Ericksen.AppendixJ MvPolynomial Matrix

/-- The scale pivot leaves no tangent freedom in a one-coordinate cone. -/
example : SeparatesSlice (0 : Matrix (Fin 0) (Fin 1) ℂ) 0 (Fin.elim0) := by
  intro v _ h _
  funext i
  fin_cases i
  exact h

/-- The rows of weights two and three acquire different factors. -/
example (φ : MvPolynomial (Fin 17) ℂ →ₐ[ℂ] ℂ) (t : ℂ) :
    orbitEval φ t (X 9) = t^2 * φ (X 9) ∧
    orbitEval φ t (X 15) = t^3 * φ (X 15) :=
  ⟨orbit_variable φ t 9,orbit_variable φ t 15⟩

/-- The vertical correction vanishes in the normalizing slot. -/
example (B : Matrix (Fin 17) (Fin 3) (MvPolynomial (Fin 17) ℂ)) (j : Fin 3)
    (x : Fin 17 → ℂ) (h : x 0 = 1) :
    eval x (horizontalRows B 0 (fun _ : Fin 1 => 0) 0 j) = 0 := by
  have w : cylinderWeight 0 = 1 := rfl
  simp [horizontalRows,eulerRows,h,w]

/-- The inverse of a denominator that survives at the point is local. -/
example (z : ℂ) (nz : z ≠ 0) :
    z⁻¹ ∈ fractionRingAt (RingHom.id ℂ) (RingHom.id ℂ) := by
  refine ⟨z⁻¹,1,z,nz,inv_mul_cancel₀ nz,inv_mul_cancel₀ nz⟩
