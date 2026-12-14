import AppendixJ.IndependentCut
import AppendixJ.EndpointCover
import AppendixJ.FiniteMixing

namespace Ericksen.AppendixJ
open MvPolynomial
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1700000
attribute [local instance] RingHom.ker_isPrime
local notation "R" => MvPolynomial (Fin 17) ℂ
variable {I : Ideal R} {s u : ℝ}

/-- All clauses are restricted to the denominators used in the
corresponding section. The two exceptional lifts are explicit. -/
structure MixingRows (I : Ideal R) (s u : ℝ) (a b : ℂ)
    (hit : cylinderPoint a ∈ zeroLocus I) : Prop where
  ordinary : (s : ℂ)*(u-1)*b + (s-u) ≠ 0 → (s : ℂ)*(u-1)*b - (s-u) ≠ 0 →
      b ≠ 0 → (((s : ℂ)-u)*b - (u-1) ≠ 0 ∨
        ((s : ℂ)*(u-1)*b + 5*(s-u) ≠ 0 ∧ 9*((s : ℂ)-u)*b + 41*(u-1) ≠ 0)) →
      RowsAtSection (ordinarySection a) (sectionCoordinates I a hit)
  plus : (s : ℂ)*(u-1)*b + (s-u) = 0 → b-1 ≠ 0 → (s : ℂ)*b-1 ≠ 0 →
      (s : ℂ)*b^2 ≠ 1 → 122*((s : ℂ)*b^2)^2 + 161*((s : ℂ)*b^2) + 6 ≠ 0 →
      RowsAtSection plusSection (sectionCoordinates I a hit)
  minus : (s : ℂ)*(u-1)*b - (s-u) = 0 → b+1 ≠ 0 → (s : ℂ)*b+1 ≠ 0 →
      (s : ℂ)*b^2 ≠ 1 → s+1 ≠ 0 → RowsAtSection minusSection (sectionCoordinates I a hit)
  quartics : s = u^2 → (u : ℂ)*b = -1 → collisionDenominator a ≠ 0 →
      FixedCollisionData a (fun i => sectionCoordinates I a hit i - algebraMap ℂ _ (cylinderPoint a i))
  poles : s = u^2 → (u : ℂ)*b = -1 → 9-26*u+9*u^2 = 0 ∨ 1-6*u+u^2 = 0 →
      LiftedLayer (Localization.AtPrime (RingHom.ker (sectionEvaluation I a hit)))
  negative : s = u^2 → (u : ℂ)*b = 1 → b+1 ≠ 0 → b ≠ 11 →
      RowsAtSection minusCollisionSection (sectionCoordinates I a hit)

structure UnmixedRows (I : Ideal R) (s u : ℝ) (hit : cylinderPoint 0 ∈ zeroLocus I)
    (d : Fin 3 → ℝ) : Prop where
  elim : EndpointElimination s u d
  first : d 0 ≠ 0 → RowsAtSection endpointFirst (sectionCoordinates I 0 hit)
  second : d 1 ≠ 0 → RowsAtSection endpointSecond (sectionCoordinates I 0 hit)
  third : d 2 ≠ 0 → RowsAtSection endpointThird (sectionCoordinates I 0 hit)
  gap : s = 2*u-1 → 17447*u-4688 ≠ 0 → RowsAtSection endpointGap (sectionCoordinates I 0 hit)

/-- Data in just the finite chart, on the domain which remains
after choosing the order of the two planar labels. -/
structure ChartRows (I : Ideal R) (s u : ℝ) : Prop where
  fixed : IndependentData I
  endpoint : ∀ h : cylinderPoint 0 ∈ zeroLocus I, ∃ d, UnmixedRows I s u h d
  moving : ∀ a : ℂ, a ≠ 0 → a^2 ≠ 11 → ∀ h : cylinderPoint a ∈ zeroLocus I,
    MixingRows I s u a (a^2) h

theorem ChartRows.bound [I.IsPrime] (rows : ChartRows I s u)
    (pos : 0 < s) (up : 0 < u) (s1 : s ≠ 1) (u1 : u ≠ 1) (su : s ≠ u)
    {a : ℂ} (good : a^2 ≠ 11) (hit : cylinderPoint a ∈ zeroLocus I) :
    Algebra.trdeg ℂ (R ⧸ I) ≤ 3 := by
  by_contra! large
  have outside := independent_outside large rows.fixed
  apply not_le_of_gt large
  by_cases ha : a = 0
  · subst a
    obtain ⟨d,z⟩ := rows.endpoint hit
    exact endpoint_component_bound I hit outside pos s1 u1 su z.elim z.first z.second z.third z.gap
  have p := rows.moving a ha good hit
  exact finite_mixing_component_bound I a ha hit outside pos up s1 u1 su _ rfl
    p.ordinary p.plus p.minus p.quartics p.poles p.negative (fun _ _ pole => (good pole).elim)

end Ericksen.AppendixJ
