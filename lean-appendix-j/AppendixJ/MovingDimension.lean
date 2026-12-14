import AppendixJ.MovingFibers
import AppendixJ.RayCylinder

namespace Ericksen.AppendixJ
open Module LinearMap MvPolynomial

/-- At a nonvertex admitting the scale lift, either the point is a
cylinder with zero projected motion or the moving fibers have the ranks
of J.2.6. No incidence hypothesis or arithmetic input is used. -/
theorem cylinder_or_projected_line {Q : Type*} [CommRing Q] [Algebra ℂ Q]
    (π : MvPolynomial (Fin 17) ℂ →ₐ[ℂ] Q) (onto : Function.Surjective π)
    (χ : Q →ₐ[ℂ] ℂ) (D : Fin 3 → Derivation ℂ Q Q) (E : Derivation ℂ Q Q)
    {s u : ℂ} (spec : SimpleRuler s 1 u) (x : Fin 17 → ℂ) (nx : x ≠ 0)
    (euler : ∀ i, χ (E (π (X i))) = jetEuler x i)
    (hom : ∀ j, ⁅E,D j⁆ = D j)
    (br : ∀ i j f, χ (⁅D i,D j⁆ f) = ∑ n, constantCoeff x i j n * χ (D n f))
    (rows : SpatialCoframe s u x ((fieldMatrix π D).map χ))
    (low : ((fieldMatrix π D).map χ).rank ≤ 2)
    (lift : jetEuler x ∈ range ((fieldMatrix π D).map χ).mulVecLin) :
    let F := (fieldMatrix π D).map χ
    (finrank ℂ (range (spatialProjection x F)) = 0 ∧
      ∃ m a b, (a ≠ 0 ∨ b ≠ 0) ∧ x = cylinderState m a b ∧
        ∀ j, F.col j = cylinderRates m a b j • jetEuler x) ∨
    (F.rank = 2 ∧ finrank ℂ (range (spatialProjection x F)) = 1 ∧
      finrank ℂ (ker (spatialProjection x F)) = 2 ∧ finrank ℂ (ker F.mulVecLin) = 1) := by
  have r := projected_rank x _ nx lift
  by_cases one : ((fieldMatrix π D).map χ).rank = 1
  · exact .inl ⟨by omega,rank_one_cylinder π onto χ D E spec x nx euler hom br rows one lift⟩
  have two : ((fieldMatrix π D).map χ).rank = 2 := by omega
  exact .inr ⟨two,moving_fiber_dimensions x _ nx lift two⟩

/-- Eliminate the first and second Chern classes of P from the Whitney
identities of the two sequences. R is an abstract commutative ring.
The identities themselves are inputs from bundle geometry. -/
theorem moving_whitney_relation {R : Type*} [CommRing R] {k l j p q : R}
    (first : p+j = 0) (second : q+p*j = 0) (add : p = k+l) (prod : q = k*l) :
    k = -l-j ∧ l^2+l*j+j^2 = 0 := by
  constructor
  · linear_combination first-add
  · linear_combination (l+j)*first-l*add-second+prod

/-- The intersection test of (R6). In dimension m at least two the
functional integrates the class after multiplication by l^(m−2).
Ampleness and global generation enter only through the three signs. -/
theorem moving_dimension_one {R : Type*} [CommRing R] {k l j p q : R}
    (first : p+j = 0) (second : q+p*j = 0) (add : p = k+l) (prod : q = k*l)
    {m : ℕ} (motion : 0 < m)
    (signs : 2 ≤ m → ∃ deg : R →+ ℤ, 0 < deg (l^2) ∧ 0 ≤ deg (l*j) ∧ 0 ≤ deg (j^2)) :
    m = 1 := by
  by_contra ne
  obtain ⟨deg,a,b,c⟩ := signs (by omega)
  have h := congrArg deg (moving_whitney_relation first second add prod).2
  rw [map_add,map_add,map_zero] at h
  omega

end Ericksen.AppendixJ
