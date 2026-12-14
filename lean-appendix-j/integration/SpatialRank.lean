import AppendixJ.FrameMinorIdeal
import Ericksen.QuotientFrameDerivations

set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1500000

namespace Ericksen.AppendixJ.Integration
open Ericksen Local Frame Plane Compatibility MvPolynomial Matrix

variable {d : V} {I : Ideal StateRing} (component : I ∈ (paperIdeal d).minimalPrimes)
local notation "Q" => StateRing ⧸ I

/-- The extra column is Euler scaling. The other columns retain the three
spatial directions in the order of the coframe circuit. -/
noncomputable def liftedField : Option (Fin 3) → Derivation ℂ Q Q
  | none => componentEulerDerivative component
  | some i => componentFrameDerivative component i

/-- Matrix of the three spatial fields on the seventeen affine readings. -/
noncomputable def spatialMatrix := fieldMatrix (Ideal.Quotient.mkₐ ℂ I) (componentFrameDerivative component)

/-- The augmented matrix measures the span of the spatial fields and Euler. -/
noncomputable def spatialEulerMatrix := fieldMatrix (Ideal.Quotient.mkₐ ℂ I) (liftedField component)

private theorem spatial_bracket_coefficients (h : Option (Fin 3)) :
    ∃ B : Matrix (Fin 3) (Fin 3) Q, ∀ j x,
      ⁅liftedField component h,componentFrameDerivative component j⁆ x =
        ∑ v, componentFrameDerivative component v x * B v j := by
  cases h with
  | none =>
    refine ⟨1,?_⟩
    intro j x
    simp [liftedField,component_euler_bracket,Matrix.one_apply]
  | some i =>
    refine ⟨fun v j => Ideal.Quotient.mk I (MvPolynomial.map Complex.ofRealHom (bracketPoly i j v)),?_⟩
    intro j x
    simpa [liftedField,mul_comm] using component_frame_bracket component i j x

private theorem augmented_bracket_coefficients (h : Option (Fin 3)) :
    ∃ B : Matrix (Option (Fin 3)) (Option (Fin 3)) Q, ∀ j x,
      ⁅liftedField component h,liftedField component j⁆ x = ∑ v, liftedField component v x * B v j := by
  obtain ⟨B,hB⟩ := spatial_bracket_coefficients component h
  let coeff : Matrix (Option (Fin 3)) (Option (Fin 3)) Q := fun v j =>
    match v,j with
    | none,_ => 0
    | some v,some j => B v j
    | some v,none => if h = some v then -1 else 0
  refine ⟨coeff,?_⟩
  intro j x
  cases j with
  | some j => simpa [Fintype.sum_option,coeff,liftedField] using hB j x
  | none =>
    cases h with
    | none => simp [Fintype.sum_option,coeff,liftedField]
    | some i =>
      change ⁅componentFrameDerivative component i,componentEulerDerivative component⁆ x = _
      rw [← lie_skew (componentFrameDerivative component i) (componentEulerDerivative component),component_euler_bracket]
      simp [Fintype.sum_option,coeff,liftedField,Derivation.neg_apply]

/-- Every rank-drop ideal of the actual spatial matrix is preserved by
each spatial field and by scaling on the given component. -/
theorem spatial_minor_differential (h : Option (Fin 3)) (k : ℕ) {p : Q}
    (mem : p ∈ minorIdeal (spatialMatrix component) k) :
    liftedField component h p ∈ minorIdeal (spatialMatrix component) k := by
  obtain ⟨B,comm⟩ := spatial_bracket_coefficients component h
  exact field_minor_stable (Ideal.Quotient.mkₐ ℂ I) Ideal.Quotient.mk_surjective _ _ B comm k mem

/-- All minor orders of the augmented spatial and Euler matrix are
preserved on the same component, including where its rank is not maximal. -/
theorem augmented_minor_differential (h : Option (Fin 3)) (k : ℕ) {p : Q}
    (mem : p ∈ minorIdeal (spatialEulerMatrix component) k) :
    liftedField component h p ∈ minorIdeal (spatialEulerMatrix component) k := by
  obtain ⟨B,comm⟩ := augmented_bracket_coefficients component h
  exact field_minor_stable (Ideal.Quotient.mkₐ ℂ I) Ideal.Quotient.mk_surjective _ _ B comm k mem

end Ericksen.AppendixJ.Integration
