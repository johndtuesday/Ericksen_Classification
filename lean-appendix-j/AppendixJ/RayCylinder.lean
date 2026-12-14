import AppendixJ.RayReduction
import AppendixJ.RayReadings

namespace Ericksen.AppendixJ

/-- Pointwise exhaustion in the seventeen-slot coordinates. -/
theorem stationary_system_cylinder {s u : ℂ} (spec : SimpleRuler s 1 u)
    {x : Fin 17 → ℂ} {k : Fin 3 → ℂ} {F : Matrix (Fin 17) (Fin 3) ℂ}
    (nx : x ≠ 0) (sel : SelectedDerivatives x F) (col : ∀ j, F.col j = k j • jetEuler x)
    (h : StationarySystem s u x k) :
    ∃ m a b, (a ≠ 0 ∨ b ≠ 0) ∧ x = cylinderState m a b ∧ k = cylinderRates m a b := by
  obtain ⟨m,a,b,hx,hk⟩ := ray_readings nx sel col (ray_system_shape spec (stationary_to_ray spec h))
  refine ⟨m,a,b,?_,hx,hk⟩
  by_contra! z
  apply h.nonzero
  rw [hk,z.1,z.2]
  funext n
  fin_cases m <;> fin_cases n <;> simp [cylinderRates]

open MvPolynomial

/-- The stationary alternative of J.2.1 in the pointwise quotient
setting. The scale-bundle input is the lift of Euler. -/
theorem rank_one_cylinder {Q : Type*} [CommRing Q] [Algebra ℂ Q]
    (π : MvPolynomial (Fin 17) ℂ →ₐ[ℂ] Q) (onto : Function.Surjective π)
    (χ : Q →ₐ[ℂ] ℂ) (D : Fin 3 → Derivation ℂ Q Q) (E : Derivation ℂ Q Q)
    {s u : ℂ} (spec : SimpleRuler s 1 u) (x : Fin 17 → ℂ) (nx : x ≠ 0)
    (euler : ∀ i, χ (E (π (X i))) = jetEuler x i)
    (hom : ∀ j, ⁅E,D j⁆ = D j)
    (br : ∀ i j f, χ (⁅D i,D j⁆ f) = ∑ n, constantCoeff x i j n * χ (D n f))
    (rows : SpatialCoframe s u x ((fieldMatrix π D).map χ))
    (rank : ((fieldMatrix π D).map χ).rank = 1)
    (lift : jetEuler x ∈ LinearMap.range ((fieldMatrix π D).map χ).mulVecLin) :
    ∃ m a b, (a ≠ 0 ∨ b ≠ 0) ∧ x = cylinderState m a b ∧
      ∀ j, ((fieldMatrix π D).map χ).col j = cylinderRates m a b j • jetEuler x := by
  obtain ⟨k,h,col⟩ := rank_one_stationary_system π onto χ D E s u x nx euler hom br rows rank lift
  obtain ⟨m,a,b,nz,hx,hk⟩ := stationary_system_cylinder spec nx rows.selected col h
  exact ⟨m,a,b,nz,hx,hk ▸ col⟩

end Ericksen.AppendixJ
