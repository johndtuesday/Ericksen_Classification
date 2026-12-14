import AppendixJ.ScaleChart
import AppendixJ.CylinderLine
import AppendixJ.ZeroLayer
import Ericksen.FrameRank
import Ericksen.FiniteBracketProjection
import Ericksen.AffineDimensionComparison

namespace Ericksen.AppendixJ.Integration
open Ericksen Local Frame Plane Compatibility MvPolynomial
open scoped BigOperators
set_option synthInstance.maxHeartbeats 200000
/-- G.S1 gives a weight-one bracket chart on every nonvertex complex point
of the actual paper ideal. -/
theorem exists_bracket_pivot {d : V} (spec : Spectrum d) {x : Fin 17 → ℂ}
    (hx : x ∈ zeroLocus (paperIdeal d)) (hne : x ≠ 0) :
    ∃ j : Fin 9, x (into17 (into15 j)) ≠ 0 := by
  by_contra! allZero
  exact hne (compatible_zero_brackets spec hx (funext allZero))

/-- Apply J.1.2 to the actual seventeen coordinates and nine bracket slots. -/
noncomputable def paperBracketChart (d : V) (i : Fin 9) :=
  bracketChart (K := ℂ) Frame.weight (zeroLocus (paperIdeal d))
    (fun u _ hx => ambient_compatible_scale d hx (u : ℂ)) (into17 (into15 i))
    (by simp [Frame.weight, into17, into15])

/-- The same bracket chart restricts to each individual minimal component;
no switching between components is hidden in passing to the relative readings. -/
theorem component_scale_closed {d : V} {I : Ideal StateRing}
    (component : I ∈ (paperIdeal d).minimalPrimes) (u : ℂˣ) (x : Fin 17 → ℂ)
    (hx : x ∈ zeroLocus I) : scale Frame.weight u x ∈ zeroLocus I := by
  classical
  intro p hp
  have decomp := sum_weightedHomogeneousComponent Frame.weight p
  rw [finsum_eq_sum _ (weightedHomogeneousComponent_finsupp (w := Frame.weight) p)] at decomp
  rw [← decomp, map_sum]
  apply Finset.sum_eq_zero
  intro k _
  change eval₂ (RingHom.id ℂ) (fun i => (u : ℂ)^Frame.weight i * x i) _ = 0
  rw [natural_weight_evaluation (RingHom.id ℂ) Frame.weight
    (weightedHomogeneousComponent_isWeightedHomogeneous k p)]
  have van := hx _ (paper_component_homogeneous component hp k)
  change eval₂ (RingHom.id ℂ) x _ = 0 at van
  rw [van, mul_zero]

noncomputable def componentBracketChart {d : V} {I : Ideal StateRing}
    (component : I ∈ (paperIdeal d).minimalPrimes) (j : Fin 9) :=
  bracketChart (K := ℂ) Frame.weight (zeroLocus I) (component_scale_closed component)
    (into17 (into15 j)) (by simp [Frame.weight, into17, into15])

/-- Evaluation of a component coordinate ring at the actual seventeen-slot
cylinder point. Membership is part of the incidence hypothesis. -/
noncomputable def cylinderEvaluation (I : Ideal StateRing) (a : ℂ)
    (onComponent : cylinderPoint a ∈ zeroLocus I) : (StateRing ⧸ I) →+* ℂ :=
  Ideal.Quotient.lift I (eval (cylinderPoint a)) (fun p hp => onComponent p hp)

/-- The chosen cylinder center is a closed complex point of its component. -/
theorem cylinder_maximal (I : Ideal StateRing) (a : ℂ)
    (onComponent : cylinderPoint a ∈ zeroLocus I) :
    (RingHom.ker (cylinderEvaluation I a onComponent)).IsMaximal := by
  apply RingHom.ker_isMaximal_of_surjective
  intro c
  exact ⟨Ideal.Quotient.mk I (C c), by simp [cylinderEvaluation]⟩

attribute [local instance] RingHom.ker_isPrime
set_option maxHeartbeats 1500000
/-- The three equations for the ordinary relative section in the affine local
ring. First choose scale A₁ = 1, then impose z₂ = z₄ = 0. -/
noncomputable def ordinaryCutIdeal (I : Ideal StateRing) (a : ℂ)
    (h : cylinderPoint a ∈ zeroLocus I) : Ideal (Localization.AtPrime
      (RingHom.ker (cylinderEvaluation I a h))) :=
  let A := Localization.AtPrime (RingHom.ker (cylinderEvaluation I a h))
  let coord (i : Fin 17) := algebraMap (StateRing ⧸ I) A (Ideal.Quotient.mk I (X i))
  Ideal.span {coord 1 - (1 : A), coord 2, coord 4}

/-- These cuts pass through the specified cylinder point at every complex
mixing angle. The isolation statement is made separately on the component. -/
theorem ordinary_cuts_through_center (I : Ideal StateRing) (a : ℂ)
    (h : cylinderPoint a ∈ zeroLocus I) : ordinaryCutIdeal I a h ≤ IsLocalRing.maximalIdeal _ := by
  let P := RingHom.ker (cylinderEvaluation I a h)
  let A := Localization.AtPrime P
  let f := algebraMap (StateRing ⧸ I) A
  have mem (u : StateRing ⧸ I) (hu : cylinderEvaluation I a h u = 0) :
      f u ∈ IsLocalRing.maximalIdeal A :=
    (show u ∈ (IsLocalRing.maximalIdeal A).comap f from
      (Localization.AtPrime.comap_maximalIdeal (I := P)).symm ▸ hu)
  apply Ideal.span_le.mpr
  intro z hz
  rcases hz with rfl | rfl | hlast
  · have atScale : cylinderEvaluation I a h (Ideal.Quotient.mk I (X 1) - 1) = 0 := by
      simp [cylinderEvaluation, cylinderPoint, cylinderPolynomials]
    change f (Ideal.Quotient.mk I (X 1)) - 1 ∈ IsLocalRing.maximalIdeal A
    have mapped := mem _ atScale
    rw [map_sub f, map_one f] at mapped
    exact mapped
  · apply mem
    simp [cylinderEvaluation, cylinderPoint, cylinderPolynomials]
  · rcases hlast with rfl
    apply mem
    simp [cylinderEvaluation, cylinderPoint, cylinderPolynomials]

/-- On an actual minimal component of the paper ideal, an Artinian ordinary
section gives affine *local* dimension at most three. Other components through
the point need not have isolated sections. -/
theorem ordinary_component_dimension (d : V)
    (I : {J : Ideal StateRing // J ∈ (paperIdeal d).minimalPrimes}) (a : ℂ)
    (h : cylinderPoint a ∈ zeroLocus I.val)
    (isolated : (ordinaryCutIdeal I.val a h).radical = IsLocalRing.maximalIdeal _) :
    ringKrullDim (Localization.AtPrime (RingHom.ker (cylinderEvaluation I.val a h))) ≤ 3 := by
  let P := RingHom.ker (cylinderEvaluation I.val a h)
  haveI : IsNoetherianRing (Localization.AtPrime P) :=
    IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
  exact affine_three_cut_dimension _ _ _ isolated

end Ericksen.AppendixJ.Integration
