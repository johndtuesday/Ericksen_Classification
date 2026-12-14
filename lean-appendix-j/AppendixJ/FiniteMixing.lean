import AppendixJ.CollisionPoles
import AppendixJ.RankLossDomains
import AppendixJ.OrdinaryCovers

set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1600000

namespace Ericksen.AppendixJ
open MvPolynomial
attribute [local instance] RingHom.ker_isPrime
local notation "R" => MvPolynomial (Fin 17) ℂ

/-- At the pole of the negative-sign collision, the planar exchange must
identify the two component rings. The isomorphism and the row identities
in the exchanged chart are inputs, not consequences of relabeling scalars. -/
def ExchangedSection (I : Ideal R) (a : ℂ) : Prop :=
  ∃ J : Ideal R, J.IsPrime ∧ Nonempty ((R ⧸ I) ≃ₐ[ℂ] (R ⧸ J)) ∧
    (∃ b : ℂ, cylinderPoint b ∉ zeroLocus J) ∧
    ∃ hit : cylinderPoint a⁻¹ ∈ zeroLocus J,
      RowsAtSection minusCollisionSection (sectionCoordinates J a⁻¹ hit)

theorem exchanged_section_bound {I : Ideal R} {a : ℂ} (exchange : ExchangedSection I a) :
    Algebra.trdeg ℂ (R ⧸ I) ≤ 3 := by
  obtain ⟨J,prime,⟨e⟩,outside,hit,rows⟩ := exchange
  letI := prime
  rw [e.trdeg_eq]
  exact section_component_bound J a⁻¹ hit minusCollisionSection outside rows

/-- Assemble the ordinary covers, both rank-loss divisors, and both
collisions for a finite nonzero mixing. Every row hypothesis is local
to the stated denominator domain. The separate pole hypotheses specify
precisely where a change of coordinates or a lifted layer is needed. -/
theorem finite_mixing_component_bound (I : Ideal R) [I.IsPrime] (a : ℂ) (ha : a ≠ 0)
    (hit : cylinderPoint a ∈ zeroLocus I) (outside : ∃ t : ℂ, cylinderPoint t ∉ zeroLocus I)
    {s u : ℝ} (pos : 0 < s) (up : 0 < u) (s1 : s ≠ 1) (u1 : u ≠ 1) (su : s ≠ u)
    (b : ℂ) (mix : b = a^2)
    (ordinary : (s : ℂ)*(u-1)*b + (s-u) ≠ 0 → (s : ℂ)*(u-1)*b - (s-u) ≠ 0 →
      b ≠ 0 → (((s : ℂ)-u)*b - (u-1) ≠ 0 ∨
        ((s : ℂ)*(u-1)*b + 5*(s-u) ≠ 0 ∧ 9*((s : ℂ)-u)*b + 41*(u-1) ≠ 0)) →
      RowsAtSection (ordinarySection a) (sectionCoordinates I a hit))
    (plus : (s : ℂ)*(u-1)*b + (s-u) = 0 → b-1 ≠ 0 → (s : ℂ)*b-1 ≠ 0 →
      (s : ℂ)*b^2 ≠ 1 → 122*((s : ℂ)*b^2)^2 + 161*((s : ℂ)*b^2) + 6 ≠ 0 →
      RowsAtSection plusSection (sectionCoordinates I a hit))
    (minus : (s : ℂ)*(u-1)*b - (s-u) = 0 → b+1 ≠ 0 → (s : ℂ)*b+1 ≠ 0 →
      (s : ℂ)*b^2 ≠ 1 → s+1 ≠ 0 → RowsAtSection minusSection (sectionCoordinates I a hit))
    (quartics : s = u^2 → (u : ℂ)*b = -1 → collisionDenominator a ≠ 0 →
      FixedCollisionData a (fun i => sectionCoordinates I a hit i - algebraMap ℂ _ (cylinderPoint a i)))
    (poles : s = u^2 → (u : ℂ)*b = -1 → 9-26*u+9*u^2 = 0 ∨ 1-6*u+u^2 = 0 →
      LiftedLayer (Localization.AtPrime (RingHom.ker (sectionEvaluation I a hit))))
    (negative : s = u^2 → (u : ℂ)*b = 1 → b+1 ≠ 0 → b ≠ 11 →
      RowsAtSection minusCollisionSection (sectionCoordinates I a hit))
    (exchange : s = u^2 → (u : ℂ)*b = 1 → b = 11 → (a⁻¹)^2 = 1/11 →
      (a⁻¹)^2 ≠ 11 → ExchangedSection I a) :
    Algebra.trdeg ℂ (R ⧸ I) ≤ 3 := by
  have simple : (s : ℂ) ≠ 1 := by exact_mod_cast s1
  have un : (u : ℂ) ≠ 0 := by exact_mod_cast up.ne'
  by_cases gp : (s : ℂ)*(u-1)*b + (s-u) = 0
  · by_cases r : (s : ℂ)*b^2 = 1
    · obtain ⟨eq,ub⟩ := plus_collision simple gp r
      have eq' : s = u^2 := by exact_mod_cast eq
      exact collision_bound_on_cover I up a (mix ▸ ub) hit (quartics eq' ub) (poles eq' ub)
    · obtain ⟨h,k,_⟩ := plus_pivot_units simple un gp
      exact section_component_bound I a hit plusSection outside
        (plus gp h k r (plus_extra_unit pos u1 su gp))
  by_cases gm : (s : ℂ)*(u-1)*b - (s-u) = 0
  · obtain ⟨h,k,_⟩ := minus_pivot_units simple un gm
    by_cases r : (s : ℂ)*b^2 = 1
    · obtain ⟨eq,ub⟩ := minus_collision simple gm r
      have eq' : s = u^2 := by exact_mod_cast eq
      by_cases pole : b = 11
      · obtain ⟨_,_,_,val,nz⟩ := minus_pole_exchange eq ub pole
        rw [mix, ← inv_pow] at val nz
        exact exchanged_section_bound (exchange eq' ub pole val nz)
      · exact section_component_bound I a hit minusCollisionSection outside (negative eq' ub h pole)
    · exact section_component_bound I a hit minusSection outside (minus gm h k r (by positivity))
  apply section_component_bound I a hit (ordinarySection a) outside
  apply ordinary gp gm (mix.symm ▸ pow_ne_zero _ ha)
  simpa only [Complex.ofReal_sub,Complex.ofReal_one] using
    ordinary_denominator_cover (H := s-u) pos (sub_ne_zero.mpr u1) b

end Ericksen.AppendixJ
