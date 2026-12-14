import AppendixJ.ScaleComponent

set_option maxHeartbeats 1300000
namespace Ericksen.AppendixJ
open MvPolynomial Matrix
local notation "P" => MvPolynomial (Fin 17) ℂ
variable {K Q : Type*} [Field K] [Algebra ℂ K] [CommRing Q] [Algebra ℂ Q]

/-- Compatibility of the tangent column with a derivation of the curve
field. The Euler column is already fixed by the weighted immersion. -/
structure CurveTangent {m : ℕ} {Z : Ideal P} {B : Matrix (Fin 17) (Fin 3) P}
    {A : Matrix (Fin m) (Fin 3) K} {h : Fin 3 → K} {φ : P →ₐ[ℂ] K}
    (G : ChartImmersion Z B φ.toRingHom A h) where
  t : Fin m
  δ : Derivation ℂ K K
  slot : ∀ n, G.J n (some t) = δ (φ (X n))

variable {m : ℕ} {Z : Ideal P} {B : Matrix (Fin 17) (Fin 3) P}
variable {A : Matrix (Fin m) (Fin 3) K} {h : Fin 3 → K} {φ : P →ₐ[ℂ] K}
variable {G : ChartImmersion Z B φ.toRingHom A h}

theorem scale_column (G : ChartImmersion Z B φ.toRingHom A h) (n : Fin 17) :
    G.J n none = φ (eulerRows n) := by
  have e := congrFun G.scale n
  simpa [mulVec,dotProduct,Fintype.sum_option,scaleEuler] using e.symm

theorem tangent_column (one : m = 1) (T : CurveTangent G) (n : Fin 17) (i : Fin 3) :
    φ (B n i) = A T.t i * T.δ (φ (X n)) + h i * φ (eulerRows n) := by
  have e : φ (B n i) = ∑ j, G.J n j * spatialRows A h j i :=
    congrArg (fun M : Matrix (Fin 17) (Fin 3) K => M n i) G.spatial
  rw [e,Fintype.sum_option,Fintype.sum_eq_single T.t]
  · simp only [scale_column G,T.slot,spatialRows]
    ring
  · intro k ne
    exact False.elim (ne (Fin.ext (by have := T.t.isLt; omega)))

/-- If the chain rule holds on the seventeen coordinate functions, it
holds in the entire quotient. The character need not be injective. -/
theorem quotient_weighted_chain (π : P →ₐ[ℂ] Q) (onto : Function.Surjective π)
    (χ : Q →ₐ[ℂ] K) (D E : Derivation ℂ Q Q) (δ : Derivation ℂ K K) (a b : K)
    (slots : ∀ n, χ (D (π (X n))) = a * δ (χ (π (X n))) + b * χ (E (π (X n)))) (p : Q) :
    χ (D p) = a * δ (χ p) + b * χ (E p) := by
  obtain ⟨q,rfl⟩ := onto p
  rw [quotient_polynomial_chain π D,quotient_polynomial_chain π E,
    show χ (π q) = (χ.comp π) q from rfl,quotient_polynomial_chain (χ.comp π) δ]
  simp only [map_sum,map_mul,AlgHom.comp_apply,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  rw [slots]
  ring

/-- Separate the horizontal and vertical coefficients of the bracket.
The extra first-order terms arise from the Euler weight of each field. -/
theorem weighted_commutator (χ : Q →ₐ[ℂ] K) (D F E : Derivation ℂ Q Q)
    (δ : Derivation ℂ K K) (a b c d : K)
    (first : ∀ p, χ (D p) = a * δ (χ p) + b * χ (E p))
    (second : ∀ p, χ (F p) = c * δ (χ p) + d * χ (E p))
    (hd : ⁅E,D⁆ = D) (hf : ⁅E,F⁆ = F) (p : Q) :
    χ (⁅D,F⁆ p) = (a * δ c - c * δ a + b*c - d*a) * δ (χ p) +
      (a * δ d - c * δ b) * χ (E p) := by
  have shift (U : Derivation ℂ Q Q) (e : ⁅E,U⁆ = U) : E (U p) = U p + U (E p) := by
    exact sub_eq_iff_eq_add.mp (show ⁅E,U⁆ p = U p by rw [e])
  rw [Derivation.commutator_apply,map_sub,first,second (D p),shift F hf,shift D hd,
    map_add,map_add,second p,first p,second (E p),first (E p)]
  simp only [map_add,Derivation.leibniz,smul_eq_mul]
  ring

end Ericksen.AppendixJ
