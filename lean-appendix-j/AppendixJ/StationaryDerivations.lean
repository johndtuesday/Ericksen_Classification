import AppendixJ.SpatialGenerators
import AppendixJ.FrameMinorIdeal

namespace Ericksen.AppendixJ
open MvPolynomial
variable {Q : Type*} [CommRing Q] [Algebra ℂ Q]
local notation "R" => MvPolynomial (Fin 17) ℂ

/-- A relation on the seventeen generators is an equality of tangent
vectors on the entire quotient, including at a singular closed point. -/
theorem proportional_at_point (π : R →ₐ[ℂ] Q) (onto : Function.Surjective π)
    (χ : Q →ₐ[ℂ] ℂ) (F E : Derivation ℂ Q Q) (k : ℂ)
    (coord : ∀ i, χ (F (π (X i))) = k * χ (E (π (X i)))) :
    ∀ f, χ (F f) = k * χ (E f) := by
  intro f
  obtain ⟨p,rfl⟩ := onto f
  rw [quotient_polynomial_chain π F,quotient_polynomial_chain π E]
  simp only [map_sum,map_mul,coord,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Euler homogeneity makes the evaluated commutator vanish at a
stationary point. The rates are point values and are never differentiated. -/
theorem stationary_commutator (χ : Q →ₐ[ℂ] ℂ) (F G E : Derivation ℂ Q Q) (r t : ℂ)
    (fr : ∀ z, χ (F z) = r * χ (E z)) (gt : ∀ z, χ (G z) = t * χ (E z))
    (ef : ⁅E,F⁆ = F) (eg : ⁅E,G⁆ = G) (f : Q) : χ (⁅F,G⁆ f) = 0 := by
  have f1 : E (F f) - F (E f) = F f := by rw [← Derivation.commutator_apply,ef]
  have g1 : E (G f) - G (E f) = G f := by rw [← Derivation.commutator_apply,eg]
  rw [Derivation.commutator_apply,map_sub,fr,gt,sub_eq_iff_eq_add.mp g1,
    sub_eq_iff_eq_add.mp f1,map_add,map_add,gt,gt,fr,fr]
  ring

/-- At a point of spatial rank one with an Euler lift, k annihilates
each of the three bracket columns. The bracket identity is required
only after evaluation, with the actual constant coframe coefficients. -/
theorem stationary_rate_annihilates (π : R →ₐ[ℂ] Q) (onto : Function.Surjective π)
    (χ : Q →ₐ[ℂ] ℂ) (D : Fin 3 → Derivation ℂ Q Q) (E : Derivation ℂ Q Q)
    (x : Fin 17 → ℂ) (nx : x ≠ 0)
    (euler : ∀ i, χ (E (π (X i))) = jetEuler x i)
    (hom : ∀ j, ⁅E,D j⁆ = D j)
    (br : ∀ i j f, χ (⁅D i,D j⁆ f) = ∑ n, constantCoeff x i j n * χ (D n f))
    (k : Fin 3 → ℂ)
    (col : ∀ j, ((fieldMatrix π D).map χ).col j = k j • jetEuler x) :
    ∀ i j, ∑ n, constantCoeff x i j n * k n = 0 := by
  have rel (j : Fin 3) := proportional_at_point π onto χ (D j) E (k j) (by
    intro i; rw [euler]; exact congrFun (col j) i)
  obtain ⟨t,ht⟩ := Function.ne_iff.mp (jet_euler_nonzero nx)
  change jetEuler x t ≠ 0 at ht
  intro i j
  have eq := stationary_commutator χ (D i) (D j) E _ _ (rel i) (rel j) (hom i) (hom j) (π (X t))
  rw [br] at eq
  simp only [rel,euler,← mul_assoc,← Finset.sum_mul] at eq
  exact (mul_eq_zero.mp eq).resolve_right ht

/-- The three rates supplied by rank one obey the commutator equations
and recover the columns of the spatial matrix simultaneously. -/
theorem rank_one_chart_rates (π : R →ₐ[ℂ] Q) (onto : Function.Surjective π)
    (χ : Q →ₐ[ℂ] ℂ) (D : Fin 3 → Derivation ℂ Q Q) (E : Derivation ℂ Q Q)
    (x : Fin 17 → ℂ) (nx : x ≠ 0)
    (euler : ∀ i, χ (E (π (X i))) = jetEuler x i)
    (hom : ∀ j, ⁅E,D j⁆ = D j)
    (br : ∀ i j f, χ (⁅D i,D j⁆ f) = ∑ n, constantCoeff x i j n * χ (D n f))
    (rank : ((fieldMatrix π D).map χ).rank = 1)
    (lift : jetEuler x ∈ LinearMap.range ((fieldMatrix π D).map χ).mulVecLin) :
    ∃ k : Fin 3 → ℂ, k ≠ 0 ∧ (∀ j, ((fieldMatrix π D).map χ).col j = k j • jetEuler x) ∧
      ∀ i j, ∑ n, constantCoeff x i j n * k n = 0 := by
  obtain ⟨k,kn,col⟩ := rank_one_rates nx _ rank lift
  exact ⟨k,kn,col,stationary_rate_annihilates π onto χ D E x nx euler hom br k col⟩

end Ericksen.AppendixJ
