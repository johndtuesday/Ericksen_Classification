import AppendixJ.FlagObstruction

namespace Ericksen.AppendixJ
open Matrix MvPolynomial
variable {K Y R Q : Type*} [Field K] [CharZero K] [Algebra ℂ K] [CommRing R]
variable [CommRing Q] [Algebra ℂ Q] {m : ℕ} {S : ScaleAtlas K Y m}
variable {A : Matrix (Fin m) (Fin 3) K} {h : Fin 3 → K}

/-- Only the rank-two branch uses a cover by two-row pivots. The
intersection and residue geometry are used in disjoint dimension ranges. -/
structure MovingInputs (R : Type*) [CommRing R] (S : ScaleAtlas K Y m)
    (A : Matrix (Fin m) (Fin 3) K) (h : Fin 3 → K) (s u : ℂ) : Prop where
  cover : FlagCover S A h
  intersection : IntersectionInput R S A h
  curve : m = 1 → ∃ G : CurveRealization S A h, MovingEquations s u G

theorem positive_rank_stationary {s u : ℂ} (spec : SimpleRuler s 1 u)
    {x : Fin 17 → ℂ} {F : Matrix (Fin 17) (Fin 3) ℂ}
    (T : ScaleTrace S) (rk : ScaleRanks S A h) (cmp : RankComparison A h x F)
    (moving : (spatialRows A h).rank = 2 → MovingInputs R S A h s u)
    (pos : 0 < F.rank) :
    F.rank = 1 ∧ jetEuler x ∈ LinearMap.range F.mulVecLin := by
  obtain ⟨low,lift⟩ := scale_at_state T rk cmp pos
  refine ⟨?_,lift⟩
  by_contra ne
  have two := cmp.spatial.symm.trans (show F.rank = 2 by omega)
  have H := moving two
  exact projected_motion_excluded T rk two H.cover H.intersection spec H.curve

local notation "P" => MvPolynomial (Fin 17) ℂ

/-- Conditional incidence at a point of an oversized component.
The center tests, the evaluated coframe, and the geometric inputs are
separate. The statement has no prescribed rank, Euler lift, or incidence assumption
at the selected point. -/
theorem oversized_cylinder_incidence {s u : ℝ} (spec : SimpleRuler (s : ℂ) 1 (u : ℂ))
    (I : Ideal P) [I.IsPrime]
    (stable : ∀ k x, x ∈ zeroLocus I → scale cylinderWeight k x ∈ zeroLocus I)
    (large : 3 < Algebra.trdeg ℂ (P ⧸ I)) (tests : CenterPivot I s u)
    (π : P →ₐ[ℂ] Q) (onto : Function.Surjective π)
    (χ : Q →ₐ[ℂ] ℂ) (D : Fin 3 → Derivation ℂ Q Q) (E : Derivation ℂ Q Q)
    (x : Fin 17 → ℂ) (hit : x ∈ zeroLocus I) (nx : x ≠ 0)
    (euler : ∀ i, χ (E (π (X i))) = jetEuler x i)
    (hom : ∀ j, ⁅E,D j⁆ = D j)
    (br : ∀ i j f, χ (⁅D i,D j⁆ f) = ∑ n, constantCoeff x i j n * χ (D n f))
    (rows : SpatialCoframe s u x ((fieldMatrix π D).map χ))
    (T : ScaleTrace S) (rk : ScaleRanks S A h)
    (cmp : RankComparison A h x ((fieldMatrix π D).map χ))
    (moving : (spatialRows A h).rank = 2 → MovingInputs R S A h s u) :
    ∃ r a b, (a ≠ 0 ∨ b ≠ 0) ∧ x = cylinderState r a b ∧
      ∀ j, ((fieldMatrix π D).map χ).col j = cylinderRates r a b j • jetEuler x := by
  have pos := oversized_spatial_rank_pos spec I stable large tests hit nx rows
  obtain ⟨one,lift⟩ := positive_rank_stationary spec T rk cmp moving pos
  exact rank_one_cylinder π onto χ D E spec x nx euler hom br rows one lift

end Ericksen.AppendixJ
