import AppendixJ.StationaryFrame

namespace Ericksen.AppendixJ

/-- The spatial derivative of the connection retains the scale term. -/
theorem stationary_connection_rate (x : Fin 17 → ℂ) (r : ℂ) (w : Fin 3 → ℂ)
    (i j l : Fin 3) :
    constantGamma (r • jetEuler x) w i j l = r * constantGamma x w i j l := by
  simp only [constantGamma,stationary_coeff_rate]
  ring

/-- The curvature test for B at a stationary ray differs from the
constant-frame curvature test by two derivatives of the scale. -/
noncomputable def stationaryCurvature (x : Fin 17 → ℂ) (k w : Fin 3 → ℂ)
    (i j n l : Fin 3) : ℂ :=
  k i*constantGamma x w j n l - k j*constantGamma x w i n l + constantCurvature x w i j n l

def StationaryFlat (x : Fin 17 → ℂ) (k w : Fin 3 → ℂ) : Prop :=
  let R := stationaryCurvature x k w
  R 0 1 1 0 = 0 ∧ R 0 2 2 0 = 0 ∧ R 1 2 2 1 = 0 ∧
  R 0 1 2 0 = 0 ∧ R 0 1 2 1 = 0 ∧ R 0 2 1 2 = 0

theorem stationary_flat_iff {x : Fin 17 → ℂ} {F : Matrix (Fin 17) (Fin 3) ℂ}
    (k : Fin 3 → ℂ) (col : ∀ j, F.col j = k j • jetEuler x) (w : Fin 3 → ℂ) :
    SpatialFlat x F w ↔ StationaryFlat x k w := by
  simp only [SpatialFlat,spatialCurvature,col,stationary_connection_rate,
    StationaryFlat,stationaryCurvature]

/-- The full algebraic input for the subsequent stationary alternatives.
Jacobi is expressed on the one alternating triple. The character equations
use the pressure rows of B evaluated on brackets of C. -/
structure StationarySystem (s u : ℂ) (x : Fin 17 → ℂ) (k : Fin 3 → ℂ) : Prop where
  nonzero : k ≠ 0
  rate : ∀ i j, ∑ n, constantCoeff x i j n * k n = 0
  derived : ∀ i j, ∑ n, stationaryCoeff x k i j n * k n = 0
  jacobi : ∀ l, let c := stationaryCoeff x k
    ∑ n, (c 1 2 n*c 0 n l+c 2 0 n*c 1 n l+c 0 1 n*c 2 n l) = 0
  forces : ∀ a i j, ∑ n, stationaryCoeff x k i j n * constantForce x a n = 0
  first : StationaryFlat x k ![1,1,1]
  second : StationaryFlat x k ![s,1,u]

open MvPolynomial

/-- Obtain all these equations from rank one, an Euler lift, and the
pointwise coframe and Lie identities on a polynomial quotient. -/
theorem rank_one_stationary_system {Q : Type*} [CommRing Q] [Algebra ℂ Q]
    (π : MvPolynomial (Fin 17) ℂ →ₐ[ℂ] Q) (onto : Function.Surjective π)
    (χ : Q →ₐ[ℂ] ℂ) (D : Fin 3 → Derivation ℂ Q Q) (E : Derivation ℂ Q Q)
    (s u : ℂ) (x : Fin 17 → ℂ) (nx : x ≠ 0)
    (euler : ∀ i, χ (E (π (X i))) = jetEuler x i)
    (hom : ∀ j, ⁅E,D j⁆ = D j)
    (br : ∀ i j f, χ (⁅D i,D j⁆ f) = ∑ n, constantCoeff x i j n * χ (D n f))
    (rows : SpatialCoframe s u x ((fieldMatrix π D).map χ))
    (rank : ((fieldMatrix π D).map χ).rank = 1)
    (lift : jetEuler x ∈ LinearMap.range ((fieldMatrix π D).map χ).mulVecLin) :
    ∃ k, StationarySystem s u x k ∧ ∀ j, ((fieldMatrix π D).map χ).col j = k j • jetEuler x := by
  obtain ⟨k,kn,col,ann⟩ := rank_one_chart_rates π onto χ D E x nx euler hom br rank lift
  exact ⟨k,⟨kn,ann,stationary_kernel_ideal x k ann,stationary_jacobi rows k col ann,
    stationary_force_character rows k col,(stationary_flat_iff k col _).mp rows.first,
    (stationary_flat_iff k col _).mp rows.second⟩,col⟩

end Ericksen.AppendixJ
